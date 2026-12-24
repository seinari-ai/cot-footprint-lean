import sys,run_qwen,json
from pathlib import Path
if __name__=='__main__':
    f=Path('results/confirm.jsonl');assert not f.exists()
    items=[x for x in json.load(open('data/instances.json')) if int(x['id'][-3:])>=100]
    assert len(items)==600
    json.dump(items,open('results/holdout.json','w'))
    sys.argv=['run_qwen.py','Qwen/Qwen3-4B',str(f),'--items','results/holdout.json','--cells','embed:cottext:parts:200,embed:cottext:parts_hide:200','--seed','275']
    run_qwen.main()
