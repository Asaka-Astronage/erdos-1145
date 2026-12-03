"""Independent integer and rational checks. No numerical packages or solver."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb
import gzip
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
def require(test,msg):
    if not test:raise ValueError(msg)
def read(name):return json.loads((HERE/name).read_text())

def validate_cal(path):
    v=json.loads(gzip.decompress(path.read_bytes()))
    k,n,local=v['K'],v['N'],v['local']
    limit=n if local else 2*n
    # Index explicit z variables in the full Farkas extension.
    z={}
    for s in range(limit+1):
        for i in range(max(0,s-n),(s+1)//2):
            z[i,s-i]=n+1+len(z)
    size=n+1+len(z)
    def row(tag,bits):
        t,*a=tag
        if t in ('hi','lo'):
            i,=a
            require(0<=i<size,'box')
            return ({i:1},bits.get(i,1)) if t=='hi' else ({i:-1},-bits.get(i,0))
        if t in ('z0','zi','zj','zm'):
            i,j=a
            h=z[i,j]
            return {'z0':({h:-1},0),'zi':({h:1,i:-1},0),
                    'zj':({h:1,j:-1},0),'zm':({i:1,j:1,h:-1},1)}[t]
        s=a[0]
        require(0<=s<=limit,'sum domain')
        left=list(range(max(0,s-n),(s+1)//2))
        di=[s//2] if s%2==0 else []
        if t in ('cover','covz'):
            require(s<=n,'coverage domain')
            if t=='cover':
                choices=a[1]
                require(len(choices)==len(left) and all(x in (i,s-i) for x,i in zip(choices,left)),'cover endpoints')
            else:choices=[z[i,s-i] for i in left]
            return {i:-1 for i in choices+di},-1
        require(t in ('cap','capz'),'row name')
        di=di if k%2==0 else []
        if t=='capz':
            return {i:1 for i in [z[j,s-j] for j in left]+di},k//2
        active=a[1]
        require(set(active)<=set(left) and len(set(active))==len(active),'capacity subset')
        return {i:1 for i in active+[s-j for j in active]+di}, k//2+len(active)
    stats=Counter()
    def visit(node,fixed):
        bits=dict(fixed)
        for tag,i,value in node.get('prop',[]):
            c,b=row(tag,bits)
            # Minimum lhs using known box rows. Each other coefficient
            # is canceled with its lower (positive) or upper (negative) box.
            minimum=sum(v*bits.get(j,int(v<0)) for j,v in c.items() if j!=i)
            if i is None:
                require(minimum>b,'no Farkas contradiction')
                require(node['prop'][-1]==[tag,i,value] and set(node)=={'prop'},'terminal row')
                stats['prop']+=1
                return
            require(i not in bits and 0<=i<=n and value in (0,1),'new bound')
            coef=c.get(i,0)
            require((value==0 and coef>0 and b-minimum<=0) or
                    (value==1 and coef<0 and b-minimum<=coef),'invalid real bound')
            bits[i]=value
        if 'dual' in node:
            lhs=Counter()
            b=0
            for w,tag in node['dual']:
                require(type(w) is int and w>0,'weight')
                c,r=row(tag,bits)
                lhs.update({j:w*v for j,v in c.items()})
                b+=w*r
            require(not any(lhs.values()) and b<0,'Farkas identity')
            stats['farkas']+=1
        else:
            i=node['condition']
            require(i not in bits and 0<=i<=min(n,44) and len(node['slices'])==2,'partition')
            for value,child in enumerate(node['slices']):
                visit(child,bits|{i:value})
    visit(v['tree'],{})
    return (k,n,local),dict(stats)

def ordered(a,b):
    return Counter(x+y for x in a for y in b)

def finite_cases():
    global_front=[1,5,11,46,60]
    local_front=[1,6,13,56,70]
    lower=read('cal_lower.json')
    for k in range(1,6):
        for local,front in enumerate((global_front,local_front)):
            n=front[k-1]
            case,stats=validate_cal(HERE/f'cal_{k}_{n}_{local}.json.gz')
            require(case==(k,n,bool(local)),'parameter mismatch')
            a=lower[f'{k},{local}']
            require(a==sorted(set(a)) and all(0<=i<n for i in a),'witness support')
            r=ordered(a,a)
            require(all(r[i]>=1 for i in range(n)),'witness hole')
            require(max(r[i] for i in range(n if local else 2*n-1))<=k,'witness cap')
            print('d=0',k,'local' if local else 'global','first empty',n,'dual slices',stats)
    supplied=read('known_windows.json')
    require([(v['K'],v['d'],v['T']) for v in supplied]==[(4,1,536),(4,2,849),(5,1,1189)],'known windows')
    for v in supplied:
        pairs=v['pairs']
        a,b=zip(*pairs)
        require(list(a)==sorted(set(a)) and list(b)==sorted(set(b)) and min(a+b)>=0,'known chain')
        require(all(abs(x-y)<=v['d'] for x,y in pairs),'known rank width')
        r=ordered(a,b)
        require(all(1<=r[i] for i in range(v['T']+1)) and max(r.values())<=v['K'],'known counts')
    print('integral comparison windows 536, 849, 1189 verified')
    a=[0,1,2,6,8]
    for shift in range(11):
        v=[(x+shift)%11 for x in a];r=ordered(v,v)
        cyclic=[r[i]+r[i+11] for i in range(11)]
        require(min(cyclic)>=1 and max(cyclic)<=4 and any(r[i]==0 for i in range(11)),'cyclic cut')
    print('cyclic control q=11, all 11 translations checked')

def u(i):return F(comb(2*i,i),4**i)

def parse_pairs(v):
    edges=list(map(tuple,v['pairs']))
    require(all(min(e)>=0 and max(e)<v['start'] and abs(e[0]-e[1])<=1 for e in edges),'prefix edges')
    require(all(a<c and b<d for (a,b),(c,d) in zip(edges,edges[1:])),'order')
    require(v['start']>44 and v['end']-v['start']>0,'prefix and tail')
    return edges

def direct_sums(edges,probs,limit,independent):
    # For each sum list the unit/coefficient-two atoms, independent of
    # the generator's diagonal-array formulas. Occupancy of a deterministic
    # edge has mean 1. Upper constraints outside a truncation are monotone.
    entries=[(a,b,F(1),False) for a,b in edges]+[(t,t,p,True) for t,p in probs.items() if p]
    rep=[F(0) for _ in range(limit+1)]
    unique=rep.copy()
    twice=rep.copy()
    largest=rep.copy()
    def add(n,w,m):
        if n<=limit:
            rep[n]+=m*w
            unique[n]+=w
            if m==1:largest[n]=max(largest[n],w)
            else:twice[n]+=w
    for i,(a,b,p,random) in enumerate(entries):
        add(a+b,p,1)
        for c,d,q,random2 in entries[:i]:
            if not independent and random and random2:continue
            if a+d==b+c:add(a+d,p*q,2)
            else:
                add(a+d,p*q,1)
                add(b+c,p*q,1)
    require(all(1<=z and r<=4 and h+l<=2 for z,r,h,l in zip(unique,rep,twice,largest)),'representation row')
    return len(rep)

def tail_cases():
    v=read('tail.json')
    pairs=parse_pairs(v)
    L=v['end'];cut=v['start']
    p=list(map(F,v['p']))
    require(len(p)==L-cut+1 and all(0<=x<=F(1,2) for x in p),'LP pair bounds')
    require(p[-1]>0,'LP tail')
    direct_sums(pairs,{i:p[min(i,L)-cut] for i in range(cut,2*L+3)},2*L+2,False)
    print('comparison LP without the Abel cut, stationary tail from',L,'p =',p[-1])
    v=read('product.json')
    pairs=parse_pairs(v)
    L=v['end'];cut=v['start'];c=F(v['c']);p=list(map(F,v['p']))
    require(len(p)==L-cut and all(0<=x<=1 for x in p) and 0<c*u(L)<=1,'Bernoulli support')
    M=2*L
    probs={i:(p[i-cut] if i<L else c*u(i)) for i in range(cut,M)}
    direct_sums(pairs,probs,M-1,True)
    a,b=map(set,zip(*pairs))
    delta=[(int(i in a)+int(i in b) if i<cut else 2*p[i-cut])-2*c*u(i) for i in range(L)]
    pos=sum(max(x,0) for x in delta)
    neg=sum(min(x,0) for x in delta)
    spread=u(M-L+1)-u(M)
    low=c*c+c*(min(sum(delta),0)*u(M)+neg*spread)
    up=c*c+c*(max(sum(delta),0)*u(M)+pos*spread)+c*u(M//2)
    # Every unit-weight atom for n>=2L involves at least one random
    # edge at site >=floor(n/2); its mean is at most c*u(floor(n/2)).
    require(2<low and up<4 and up/2+c*u(M//2)<2,'uniform tail bounds')
    print('all-window order-1 PSD, n <',M,'direct and n >=',M,'uniform bound')
    for name,x in [('r lower',low),('r upper',up),('cap-cut upper',up/2+c*u(M//2))]:
        print(' ',name,'in',str(x.numerator*1000//x.denominator)+'/1000 ..',
              str(-(-x.numerator*1000//x.denominator))+'/1000')

def uniform_checks():
    # PSD of the sign examples and moment inequalities follows from the
    # probability construction in FORMULATION; check every scalar bound here.
    c=F(13,8)
    L=132
    v=read('product.json')
    a,b=map(set,zip(*v['pairs']))
    pp=list(map(F,v['p']))
    delta=[(int(i in a)+int(i in b) if i<v['start'] else 2*pp[i-v['start']])-2*c*u(i) for i in range(L)]
    M=396
    spread=u(M-L+1)-u(M)
    lower=c*c+c*(min(sum(delta),0)*u(M)+sum(min(x,0) for x in delta)*spread)
    upper=c*c+c*(max(sum(delta),0)*u(M)+sum(max(x,0) for x in delta)*spread)+c*u(M//2)
    R=1024
    loss=2*c*F(1,32) # u(R) <= 1/sqrt(R+1)
    require(lower-loss>2 and upper+loss<F(7,2),'order-1 paired-color tail')
    require(F(7,4)+c*F(1,22)<2,'order-1 duplicate cuts for n>=R')
    # One explicit second-order localizer destroying the start-zero law.
    def conditional(j,bit):
        n=94
        def tail(i):return F(bit) if i==j else (pp[i-87] if i>=87 else F(0))
        mu=sum((int(i in a)+tail(i))*(int(n-i in b)+tail(n-i)) for i in range(n+1))
        return mu+tail(47)*(1-tail(47))
    require(conditional(92,1)==F(67,16) and pp[92-87]==F(9,32),'localizer')
    print('colored order-1 extension, E[X92 (4-r94)] =',pp[5]*(4-conditional(92,1)))
    # No prescribed forbidden pattern can appear in the block law.
    pairs=set(map(tuple,v['pairs']))
    for name in ['pattern.json','hole_4_1.json','hole_4_2.json','hole_5_1.json']:
        cfg=read(name)
        mandatory=cfg['mandatory'] if 'mandatory' in cfg else cfg['pairs']
        impossible=any((max(x,y)<87 and (x,y) not in pairs)
                       or (87<=min(x,y) and max(x,y)<1024 and x!=y) for x,y in mandatory)
        require(impossible,'forbidden pattern in product law')
    # Finite Fourier/LP cut. Use h>=1 and m>=m0*h^2; sqrt(1-t)<=2/sqrt(m).
    root=76800000
    require(F(1,80)+F(6*160000,root)<=F(1,40),'removed arc')
    require(F(1,128)+F(1,2**20)<F(1,120) and F(4,root)<F(1,1000),'holes and diagonal')
    # V = E[(r-5/2)^2], S <= V + 5*eps + eps^2, S+L=mu.
    require(F(7,4)-F(5,40)-F(1,1600)-F(8,120)-F(3,1000)>4*F(3,8),'Abel dual')
    require(all((r-2)*(r-4)<=3*(r%2)+8*(r==0) for r in range(6)),'integer level row')
    # All sufficiently large m, using only rational envelopes.
    require(F(2,2**20)<F(1,700)**2 and 4*(R+1)<65**2,'tail scale')
    require(F(65,700)+F(2,2**10)<F(1,10),'colored mass omitted')
    require(c*F(9,10)/3>F(12,25) and 2*F(12,25)**2-2*c/700>F(3,8),'order-1 mixed mass')
    # For d=0, the limiting SOS gap from the variance inequalities.
    require(F(8)-F(25,4)==F(7,4),'Abel SOS')
    # Late cover, full moment order 2.
    eta=F(1,16);c=F(5,2);J=512;h0=8192
    loss=sum(max(F(0),c*u(i)-eta) for i in range(J))
    require(c*u(J)<=eta and loss<32 and 3*(h0-J+1)+1>150**2,'clipped binomial kernel')
    r_err=F(33,64);u_err=F(2,5);d_err=F(1,8)
    require(eta*c*c*F(2,3)<r_err**2 and eta*c*c*F(11,27)<u_err**2 and eta*c*c/27<d_err**2,'projection norms')
    require(c*c/3+4*eta+r_err+1<4 and c*c/18+2*eta+d_err+1<2,'second-order caps')
    require(F(5,18)*(c*c-2*c*32/150-eta**2)-eta**2-u_err>1,'second-order coverage')
    require(F(6,2**20)<F(1,400)**2 and F(32,400)/c+F(4,2**10)<F(1,16),'late colored mass omitted')
    require(F(98,2**20)<F(1,16) and c*F(1,2)*F(15,16)**2>1 and F(2,3)-c/700>F(3,8),'late mixed mass')
    print('finite Abel cut L > 3/8, d=0 contradiction for every fixed start')
    print('second-order positive model from normalized start',96+3*h0+1)

if __name__=='__main__':
    finite_cases()
    tail_cases()
    uniform_checks()
