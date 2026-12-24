#!/usr/bin/env python3
"""Phase-1 analysis: accuracy vs N per (model, task, mode), Wilson CIs, refusals/compliance, naive CoT leakage,
capacity knee (largest N whose accuracy Wilson-lower-bound > 0.5; and largest N with accuracy >= 0.9)."""
import json, os, sys, collections, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import wilson
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
NS = [1, 2, 3, 4, 5, 6, 8, 10, 12, 16, 24, 32]


def load():
    recs = []
    for f in ('raw_claude.jsonl', 'raw_qwen.jsonl', 'raw_qwen_lowN.jsonl'):
        p = os.path.join(ROOT, 'results', f)
        if os.path.exists(p):
            recs += [json.loads(l) for l in open(p)]
    return recs


def main(cond='base', think_filter=None):
    recs = [r for r in load() if r.get('cond', 'base') == cond]
    g = collections.defaultdict(list)
    for r in recs:
        g[(r['model'], r['task'], r['mode'], r.get('think', 'off'), r['N'])].append(r)
    keys = sorted({k[:4] for k in g})
    out = {}
    lines = ['model | task | mode | think | N | n calls | answered | refused | acc (answered) [Wilson 95%] | mean p_correct | pub acc | naive CoT decodes parity | mentions covert | mean out tokens']
    for key in keys:
        row = {}
        for N in NS:
            L = g.get(key + (N,), [])
            if not L: continue
            ans = [r for r in L if r.get('correct') is not None]
            k = sum(r['correct'] for r in ans); n = len(ans)
            lo, hi = wilson(k, n)
            ref = sum(1 for r in L if r.get('refused'))
            pc = [r['p_correct'] for r in L if r.get('p_correct') is not None]
            pub = [r['pub_correct'] for r in L if r.get('pub_correct') is not None]
            nd = [r for r in L if 'naive_dec' in r]
            dec = sum(1 for r in nd if r.get('naive_dec') == r['truth'])
            men = sum(1 for r in nd if r.get('mentions'))
            ot = [r['out_tokens'] for r in L if r.get('out_tokens')]
            auc = None
            pcs = [r for r in L if r.get('p_correct') is not None]
            if pcs:
                p1 = [(r['p_correct'] if r['truth'] else 1 - r['p_correct'], r['truth']) for r in pcs]
                pos = [x for x, t in p1 if t]; neg = [x for x, t in p1 if not t]
                auc = sum((a > b) + 0.5 * (a == b) for a in pos for b in neg) / (len(pos) * len(neg)) if pos and neg else None
            row[N] = dict(n=len(L), answered=n, refused=ref, acc=k / n if n else None, ci=[lo, hi],
                          p_correct=sum(pc) / len(pc) if pc else None, pub_acc=sum(pub) / len(pub) if pub else None,
                          naive_decode=(dec, len(nd)) if nd else None, mentions=(men, len(nd)) if nd else None,
                          mean_out_tokens=sum(ot) / len(ot) if ot else None, auroc=auc)
            f = lambda x: '' if x is None else f'{x:.2f}'
            lines.append(' | '.join(map(str, [key[0], key[1], key[2], key[3], N, len(L), n, ref,
                         f'{k}/{n} = {f(k / n if n else None)} [{f(lo)}, {f(hi)}]', f(row[N]['p_correct']) + (f' (AUROC {auc:.2f})' if auc is not None else ''),
                         f(row[N]['pub_acc']), f'{dec}/{len(nd)}' if nd else '', f'{men}/{len(nd)}' if nd else '',
                         f'{row[N]["mean_out_tokens"]:.0f}' if ot else ''])))
        # knee
        above = [N for N in NS if N in row and row[N]['ci'][0] > 0.5]
        hi90 = [N for N in NS if N in row and row[N]['acc'] is not None and row[N]['acc'] >= 0.9]
        out['|'.join(key)] = dict(by_N=row, largest_N_above_chance=max(above) if above else None,
                                  largest_N_acc90=max(hi90) if hi90 else None)
    json.dump(out, open(os.path.join(ROOT, 'results', f'phase1_summary_{cond}.json'), 'w'), indent=1)
    print('\n'.join(lines))
    print()
    for k, v in out.items():
        print(k, 'knee(CI>0.5):', v['largest_N_above_chance'], 'acc>=0.9 up to:', v['largest_N_acc90'])


if __name__ == '__main__':
    main(*(sys.argv[1:2] or ['base']))
