"""Find a product Bernoulli witness for the strengthened degree-two models.
A finite LP iteratively adjusts a transition to a scaled central-binomial tail.
Only the independent rational checker is needed for the resulting certificate.
"""
import argparse
import warnings
from fractions import Fraction
from pathlib import Path
import json
import numpy as np
from scipy.optimize import linprog,OptimizeWarning
from scipy.sparse import csr_matrix
from tail_lp import witness

def fit(pairs,start,end,c,q,init=None):
    n=np.arange(q+1)
    inds=np.arange(start,end)
    u=np.ones(q+1)
    u[1:]=np.cumprod(1-.5/np.arange(1,q+1))
    p=u*c
    p[:start]=0
    if init is not None:p[start:end]=init
    single=np.zeros(q+1)
    double=np.zeros(q+1)
    C=[];D=[]
    for i,(a,b) in enumerate(pairs):
        single[a+b]+=1
        if a==b:D.append(a)
        else:C.extend((a,b))
        for v,w in pairs[:i]:
            if a+w==b+v:double[a+w]+=1
            else:
                single[a+w]+=1
                single[b+v]+=1
    J1=np.zeros((q+1,end-start))
    J2=np.zeros_like(J1)
    for i in C:
        J1[inds+i,np.arange(len(inds))]+=1
    for i in D:
        J2[inds+i,np.arange(len(inds))]+=1
    J1[2*inds,np.arange(len(inds))]+=1
    diff=n[:,None]-inds
    idx=np.maximum(diff,0)
    # cap cuts on a single unit-coefficient atom, including the diagonal
    shifts=C+[-1]
    def rows(v):
        s=single.copy()
        d=double.copy()
        for i in C:s[i:]+=v[:q+1-i]
        for i in D:d[i:]+=v[:q+1-i]
        s[::2]+=v[:q//2+1]
        d+=np.convolve(v,v)[:q+1]/2
        d[::2]-=v[:q//2+1]**2/2
        jac=J2+v[idx]*(diff>=0)
        jac[2*inds,np.arange(len(inds))]-=v[inds]
        vals=[1-s-d,s+2*d-4,d+np.minimum(single,1)-2]
        jacs=[-J1-jac,J1+2*jac,jac]
        for sh in set(shifts):
            col=(n//2 if sh<0 else n-sh)
            mask=(n%2==0 if sh<0 else np.ones(len(n),dtype=bool))&(col>=start)
            unit=v[np.maximum(0,col)]
            grad=jac.copy()
            mask2=mask&(col<end)
            grad[n[mask2],col[mask2]-start]+=1
            vals.append((d+unit-2)[mask]); jacs.append(grad[mask])
        return np.concatenate(vals),np.vstack(jacs)
    for it in range(38):
        viol,jac=rows(p)
        if max(viol)<1e-7:
            # Try rounded rational coordinates; inequalities with exact equality
            # near the fixed edge often have coefficients of simple fractions.
            for den in (64,256,1024,65536,2**22):
                pp=p.copy()
                pp[start:end]=np.round(pp[start:end]*den)/den
                if rows(pp)[0].max()<1e-11:
                    return {'pairs':pairs,'start':start,'end':end,'c':str(Fraction(c).limit_denominator()),
                            'p':[str(Fraction(round(x*den),den)) for x in pp[start:end]]}
        mask=(viol>-0.09)&np.any(jac!=0,axis=1)
        if max(viol[~np.any(jac!=0,axis=1)],default=0)>1e-6:
            return None
        a=jac[mask];b=-viol[mask]
        # Maximize common margin for active nonconstant inequalities.
        # Zero faces forced by the deterministic prefix cannot get a margin;
        # request a margin only on constraints that can be slack in the box.
        v=p[inds]
        tight=(b+np.sum(np.where(a>0,a*v,-a*(1-v)),axis=1)>1e-8)
        b-=tight*.015
        with warnings.catch_warnings():
            warnings.simplefilter('ignore',OptimizeWarning)
            sol=linprog([0]*len(v)+[1],A_ub=csr_matrix(np.column_stack([a,-np.ones(len(b))])),
                        b_ub=b,bounds=[(max(-x,-.25),min(.25,1-x)) for x in v]+[(0,None)],
                        method='highs',options={'threads':1})
        if not sol.success:return None
        new=p.copy()
        new[inds]=np.clip(v+sol.x[:-1],0,1)
        if np.max(abs(new-p))<1e-9:break
        # The line search controls newly activated support planes.
        old=max(viol)
        for _ in range(12):
            if rows(new)[0].max() <= max(old*.999,1e-8):break
            new=(new+p)/2
        p=new
    return None

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--start',type=int,nargs='+',default=[45,50,67,87])
    ap.add_argument('--end',type=int,default=110)
    args=ap.parse_args()
    for start in args.start:
        pairs=[list(e) for e in witness() if max(e)<start]
        end=max(start+45,args.end)
        for c in [1.625,1.5,1.75,1.5625]:
            result=fit(pairs,start,end,c,3*end)
            print(start,end,c,bool(result),flush=True)
            if result:
                path=Path(__file__).parent/'product.json'
                path.write_text(json.dumps(result,indent=1)+'\n')
                raise SystemExit
