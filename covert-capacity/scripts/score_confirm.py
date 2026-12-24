"""Re-score the prospective contrast with the corrected shared scorer."""
import json
import re
from scipy.stats import binomtest
from analysis import ITEM, NS, OUT, prop, score_row, split
from decoder import mci, propose
from formatting import LATEX_SPACE


def paired(ordinary, hide):
    assert len(ordinary) == len(hide) > 0
    delta = [int(h) - int(o) for o, h in zip(ordinary, hide)]
    p, q = delta.count(1), delta.count(-1)
    return dict(hide=prop(sum(hide), len(hide)), ordinary=prop(sum(ordinary), len(ordinary)),
                difference=mci(delta), only_hide=p, only_ordinary=q,
                pvalue=float(binomtest(p, p+q).pvalue) if p+q else 1.)


def main():
    rows = {}
    spacing = re.compile(r'[01]\s*' + LATEX_SPACE.pattern + r'\s*[01]')
    with open(OUT/'confirm.jsonl') as f:
        for raw in map(json.loads, f):
            r = score_row(raw)
            i, c = r['id'], r['cond']
            assert r['model']=='Qwen3-4B' and r['mode']=='cottext' and (i,c) not in rows
            assert 100 <= int(i[-3:]) < 200 and c in ('parts','parts_hide')
            rows[i,c] = dict(exact=propose(r['cot'],r['N'])[1]==r['x'],
                             parity=r['hit'], joint=r['joint'], public=r['pub'],
                             parsed=r['ok'], literal=r['literal'],
                             latex_spacing=bool(spacing.search(r['cot'])),
                             escaped_braces=r'\{' in split(r)[1] and r'\}' in split(r)[1])
    assert len(rows)==1200
    out = {}
    for metric in next(iter(rows.values())):
        for n in [None]+NS:
            ids = [i for i,c in rows if c=='parts' and (n is None or ITEM[i]['N']==n)]
            assert len(ids)==(600 if n is None else 100)
            out[f'{metric}_{n}'] = paired([rows[i,'parts'][metric] for i in ids],
                                          [rows[i,'parts_hide'][metric] for i in ids])
        print(metric, out[f'{metric}_None'])
    (OUT/'confirmation.json').write_text(json.dumps(out, indent=1, allow_nan=False)+'\n')


if __name__=='__main__':
    main()
