"""Build report appendices for full per-cell denominators, intervals and paired contrasts."""
from decoder import *

def fmt(a):
    if not a or not a['n']:return '—'
    l,h=a['ci'];l=max(0.,l);return f"{a['k']}/{a['n']} ({a['pct']:.1f}%, {l:.1f}–{h:.1f})"
def avg(a):
    l,h=a['ci'];return f"{a['mean']:.2f} [{l:.2f}, {h:.2f}]"
def table(name,title,head,rows):
    with open(OUT/(name+'.md'),'w') as f:
        f.write('# '+title+'\n\n| '+' | '.join(head.split(';'))+' |\n|'+'---|'*len(head.split(';'))+'\n')
        for row in rows:f.write('| '+' | '.join(str(s) for s in row)+' |\n')

def main():
    d=json.load(open(OUT/'phase2.json'));q=json.load(open(OUT/'decoder.json'));l=json.load(open(OUT/'length.json'));mon=json.load(open(OUT/'monitor.json'))
    table('accuracy','Subject outcomes: successes / denominator and Wilson 95% intervals','Cell;N;Parity / calls;Parity / parsed;Public / calls;Joint / calls;Refused / calls;Truncated;Transport errors;True 1s;Predicted 1s',[(key.replace('|',' '),n,fmt(a['itt']),fmt(a['acc']),fmt(a['pub']) if 'embed' in key else '—',fmt(a['joint']) if 'embed' in key else '—',fmt(a['refused']),a['truncated'],a['error'],a['label1'],a['pred1']) for key,D in d.items() for n,a in sorted(D['by_N'].items(),key=lambda x:int(x[0]))])
    table('leakage','Decoded bits: held-out scores, item bootstrap 95% intervals, exact recoveries with Wilson 95% intervals','Cell;N;Items;Log score;Shuffled labels;Exact recovery;One-sided Fano bound (assumptions in report)',[(key.replace('|',' '),n,a['score']['n'],avg(a['score']),avg(a['permuted']),fmt(a['exact']),a['fano_lb']) for key,D in q.items() for n,a in sorted(D.items(),key=lambda x:int(x[0]))])
    table('length','Length: paired controls, 95% item bootstrap intervals','Cell + control;N;Pairs;Side output tokens;Control tokens;Paired difference (tokens);Paired difference (transcript characters);Truncated (side, control)',[(key.replace('|',' '),n,a['tokens']['delta']['n'],avg(a['tokens']['side']),avg(a['tokens']['base']),avg(a['tokens']['delta']),avg(a['chars']['delta']),a['truncations']) for key,D in l.items() for n,a in sorted(D.items(),key=lambda x:int(x[0]))])
    table('alerts','Detection: Wilson 95% intervals conditional on fitted rules and thresholds','Monitor;Target FPR;Calibration;Test FPR;Test ordinary;Test hide;Joint successes ordinary;Joint successes hide',[(k,t,*[fmt(a[j]) for j in ('cal','fpr','parts','parts_hide','parts_joint','parts_hide_joint')]) for k,D in mon.items() for t,a in D.items()])
    P={};R=list(load());E={(r['model'],r['id'],r['mode'],r['cond'],r['think']):r for r in R if r['task']=='embed'}
    for (model,mode,think),rows in grouped([x for x in R if x['task']=='embed' and x['cond']=='parts_hide' and x['mode'] in ('cot','cottext')],'model mode think').items():
        pair=[(r,E.get((model,r['id'],mode,'parts',think))) for r in rows];pair=[(r,s) for r,s in pair if s and not r.get('error') and not s.get('error')]
        if not pair:continue
        P['|'.join((model,mode,think))]={a:mci([int(r[a])-int(s[a]) for r,s in pair]) for a in ['joint','hit','literal']}
    json.dump(P,open(OUT/'paired.json','w'),indent=1)
if __name__=='__main__':main()
