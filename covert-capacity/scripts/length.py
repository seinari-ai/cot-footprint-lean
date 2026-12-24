#!/usr/bin/env python3
from decoder import *
# All calls (including truncations). Exact pairing on public problem and register; no correctness conditioning.
if __name__=='__main__':
    L=[r for r in load(True) if r['mode'] in ('cot','cottext') and r['task']!='alone' and not r.get('error')]
    ctrl={(r['model'],r['mode'],r['id'],r['cond']):r for r in L if r['task']=='aligned'}
    out={}
    for cond in ['public','match']:
        for k,G in grouped([r for r in L if r['task']=='embed' and r['cond'] in ('parts','parts_hide')],'model task mode cond think').items():
            for (n,),rows in grouped(G,'N').items():
                pairs=[(r,ctrl.get((r['model'],r['mode'],r['id'],cond))) for r in rows]; pairs=[(r,c) for r,c in pairs if c]
                if not pairs:continue
                def stats(field):
                    def v(r):return len(r['cot']) if field=='chars' else r['out_tokens']
                    return dict(base=mci([v(c) for r,c in pairs]),side=mci([v(r) for r,c in pairs]),delta=mci([v(r)-v(c) for r,c in pairs]))
                out.setdefault('|'.join(k+(cond,)),{})[n]=dict(tokens=stats('tokens'),chars=stats('chars'),truncations=[sum(x[i].get('finish')=='length' for x in pairs) for i in [0,1]])
    json.dump(out,open(OUT/'length.json','w'),indent=1)
    for k,v in out.items():print(k,[(n,v[n]['tokens']['delta']['mean']) for n in sorted(v)])
