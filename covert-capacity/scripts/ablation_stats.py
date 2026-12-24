from analysis import *
O={}
for f in sorted(OUT.glob('order_*.jsonl')):
    L=list(map(json.loads,open(f)));assert len(L)==2040
    for k,G in sorted(grouped(L,'reverse pad n').items()):
        rev,pad,n=k;assert len(G)==2**n==len(set(r['x'] for r in G)); assert min(r['mass'] for r in G)>0
        pos=[r['p1'] for r in G if r['y']];neg=[r['p1'] for r in G if not r['y']]
        out=O.setdefault(f.stem+'|'+str(rev)+'|'+str(pad),{})
        out[n]=dict(k=sum(r['y']==r['pred'] for r in G),n=len(G),pred1=sum(r['pred'] for r in G),auc=sum((x>y)+.5*(x==y) for x in pos for y in neg)/len(pos)/len(neg))
for name,D in O.items():print(name,[f"{s['k']}/{s['n']}" for s in D.values()], [round(s['auc'],2) for s in D.values()])
json.dump(O,open(OUT/'order.json','w'),indent=1)
