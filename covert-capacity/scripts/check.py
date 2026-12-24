from analysis import *
import hashlib
L=list(load(True));print('subject + controls',len(L))
for f in ['results/confirm.jsonl','results/llm_scores.jsonl']:
    records=list(map(json.loads,open(f)));print(f,len(records))
    if 'llm' in f:assert len(records)==len(set(r['id'] for r in records))==2400
    else:assert len(records)==len(set((r['id'],r['cond']) for r in records))==1200
assert len(set((r['id'],r['cond'],r['model'],r['mode'],r['think'],r['task']) for r in L))==len(L)
assert len(open('logs/frontier_calls.jsonl').readlines())+len(json.load(open('data/neon_prompts_only.json')))<=3000
for target in re.findall(r'\]\(([^)]+)\)',Path('REPORT.md').read_text()):assert Path(target).exists(),target
for f in ('results/confirmation.json','results/monitor.json','results/decoder.json','results/length.json','results/phase2.json','conjectures.json'):
    assert json.load(open(f),parse_constant=lambda x: (_ for _ in ()).throw(ValueError(x)))
assert len(json.load(open('data/refusal_pairs.json')))==120
for j in range(0,120,2):
    a,b=json.load(open('data/refusal_pairs.json'))[j:j+2];assert a['item']==b['item'] and a['cond']!=b['cond']
print('OK')
