from pathlib import Path
import subprocess,json,sys,time
from block_batch import ROOT
from packet_cycles import TYPES
def run(s):
    dest=ROOT/'evidence'/f'blocks_s{s}.coords.jsonl';old=set()
    if dest.exists():
        old={tuple(r['types']) for r in map(json.loads,dest.read_text().splitlines()) if r['status']=='UNSAT'}
    for r in map(json.loads,(ROOT/'evidence'/f'blocks_s{s}.jsonl').read_text().splitlines()):
        if r.get('status')!='EXHAUSTED' or tuple(r['types']) in old:continue
        inp=''.join(' '.join(str(x) for part in TYPES[i] for x in part)+'\n' for i in r['types'])
        result=json.loads(subprocess.check_output([ROOT/'build/block_coordinates',str(s),str(r['best']+1),'150'],text=True,input=inp))
        result['types']=r['types']
        with dest.open('a') as f:f.write(json.dumps(result,separators=(',',':'))+'\n')
if __name__=='__main__':
    for arg in sys.argv[1:]:run(int(arg))
