import json,subprocess,sys
from math import comb
from core_search import ROOT,seedpair
from complete_walk import check
def run(k,d,h,sec,verify=False,sat=False):
    p,last=seedpair(k,d);t=last+1
    rec=json.loads(subprocess.check_output([ROOT/('build/edit_verify_sat' if sat else 'build/edit_verify' if verify else 'build/edit_exact'),str(k),str(d),str(t),str(h),str(sec)],
                       input=''.join(f'{x} {y}\n' for x,y in p),text=True))
    source=ROOT/'evidence'/f'domain{k}{d}_{h}.txt'
    if source.exists():assert rec['domain']==len(source.read_text().splitlines())
    if rec['status']=='UNSAT':assert rec['deletions']==comb(len(p),h)
    if rec['status']=='SAT':assert check(rec)>=t and len(set(p)-set(zip(rec['A'],rec['B'])))<=h
    file=ROOT/'evidence'/f'{"satverify" if sat else "verify" if verify else "exact"}{k}{d}_{h}.json'
    file.write_text(json.dumps(rec,indent=1)+'\n');print(rec,flush=True)
if __name__=='__main__':
    h,sec=map(int,sys.argv[1:3])
    for key in sys.argv[3:] or ['41','42','51']:run(int(key[0]),int(key[1]),h,sec,key.endswith("v"),key.endswith("s"))
