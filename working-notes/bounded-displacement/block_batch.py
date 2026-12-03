"""One thread. Record a checkpoint after completing each clique and start."""
import json
import subprocess
import sys
from pathlib import Path
ROOT = Path(__file__).resolve().parent
OLD = ROOT.parent / "20261129-1022_q_et_bounded_gap_r2"
def cliques():
    return [r["remaining"] for r in json.loads((OLD/"evidence/prune2_K4.json").read_text())
            if len(r["initial"])==4 and not r["waves"]]
if __name__=="__main__":
    for s in map(int,sys.argv[1:]):
        for c in cliques():
            rec=subprocess.check_output([ROOT/"build/block_rank","4",str(s),"400","90",*map(str,c)],text=True)
            with (ROOT/"evidence"/f"blocks_s{s}.jsonl").open("a") as f:f.write(rec)
