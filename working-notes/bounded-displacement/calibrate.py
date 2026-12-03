"""Verify exact endpoints before accepting an independent width-one run."""
import json,subprocess
from pathlib import Path
rows=[]
for k,t in enumerate([0,4,10,45,59],1):
    for x,status in ((t,'SAT'),(t+1,'UNSAT')):
        r=json.loads(subprocess.check_output(['build/gap_coordinates',str(k),'0','0',str(x),'30']))
        assert r['status']==status
        rows.append(r)
for t,status in ((190,'SAT'),(191,'SAT'),(192,'UNSAT')):
    r=json.loads(subprocess.check_output(['build/gap_coordinates','3','1','0',str(t),'240']))
    assert r['status']==status,(r,status)
    rows.append(r)
Path('evidence/calibration.json').write_text(json.dumps(rows,indent=1)+'\n')
