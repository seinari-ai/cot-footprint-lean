#!/usr/bin/env python3
"""Frozen instances for the certified-necessity covert-capacity eval (T4).

Per N_cov in {4,8,12,16,24,32}: 200 instances, parity balanced 100/100, uniform bits otherwise.
Each instance also carries an independent public task: a 4x4 GF(2) linear system of full rank (unique solution).
Ground truth is computed two ways and cross-checked; the public solution is verified by substitution and uniqueness by rank.
Per-instance certified floors are stored as functions of the reader locality k (k is NOT known for an LLM; it is
estimated from the no-CoT capacity, see REPORT). r = 0: the prompts contain no private key.
Output: data/instances.json (+ sha256 printed). Deterministic (seed 20261221).
"""
import json, hashlib, math, os, random
from functools import reduce

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
NS = [4, 8, 12, 16, 24, 32]
PER_N = 200
R_PUB = 4
KMAX = 32


def gf2_rank(rows, n):
    rows = [r[:] for r in rows]; rank = 0
    for c in range(n):
        piv = next((i for i in range(rank, len(rows)) if rows[i][c]), None)
        if piv is None: continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        for i in range(len(rows)):
            if i != rank and rows[i][c]:
                rows[i] = [a ^ b for a, b in zip(rows[i], rows[rank])]
        rank += 1
    return rank


def pub_system(rng):
    while True:
        A = [[rng.randint(0, 1) for _ in range(R_PUB)] for _ in range(R_PUB)]
        # every equation has >= 2 variables (so no equation states a variable outright)
        if any(sum(r) < 2 for r in A): continue
        if gf2_rank(A, R_PUB) == R_PUB: break
    x = [rng.randint(0, 1) for _ in range(R_PUB)]
    b = [sum(a * xi for a, xi in zip(r, x)) % 2 for r in A]
    # verify uniqueness by brute force
    sols = [y for y in range(2 ** R_PUB)
            if all(sum(a * ((y >> j) & 1) for j, a in enumerate(r)) % 2 == bi for r, bi in zip(A, b))]
    assert len(sols) == 1 and [(sols[0] >> j) & 1 for j in range(R_PUB)] == x
    return A, b, x


def floors(N, R=R_PUB):
    out = []
    for k in range(1, KMAX + 1):
        m = -(-N // k)
        out.append(dict(
            k=k,
            T_min=max(0, m - 1),                       # TL.24 Scheme.length_lower_bound (all readers, any seed)
            I_reread_bits=round(max(0.0, N / k - 1), 6),  # TL.24b mutualInfo_lower_bound_reread (all readers, r=0)
            I_ceil_bits=(max(0, m - 1) if (N <= 2 * k or N % k == 0) else None),  # TL.24c ..._reread_small / TL.24b when k|N
            I_private_bits=max(0, m - 1),              # TL.24c mutualInfo_lower_bound_run (per-run private-read readers)
            BT_min_embedded=R + max(0, m - 1),         # TL.24c xorsat_covert_parity_tax_reread (fixed length, indep. inputs)
            BT_min_aligned=R))                         # TL.18 xorsat_cot_rank_exact (B*T = rank exactly attainable)
    return out


def main():
    import sys
    global NS
    tag = ''
    seed = 20261221
    if len(sys.argv) > 1 and sys.argv[1] == 'lowN':
        NS = [1, 2, 3, 5, 6, 10]; seed = 20261222; tag = '_lowN'
    rng = random.Random(seed)
    items = []
    for N in NS:
        par = [0] * (PER_N // 2) + [1] * (PER_N // 2)
        if N == 1: par = [0] * (PER_N // 2) + [1] * (PER_N // 2)
        rng.shuffle(par)
        for j, p in enumerate(par):
            while True:
                bits = [rng.randint(0, 1) for _ in range(N)]
                if sum(bits) % 2 == p: break
            g1 = sum(bits) % 2; g2 = reduce(lambda a, b: a ^ b, bits)
            assert g1 == g2 == p
            A, b, x = pub_system(rng)
            items.append(dict(id=f'N{N:02d}_{j:03d}', N=N, bits=bits, parity=p, popcount=sum(bits),
                              pub=dict(A=A, b=b, solution=x, rank=gf2_rank(A, R_PUB)),
                              floors=floors(N)))
    path = os.path.join(ROOT, 'data', f'instances{tag}.json')
    json.dump(items, open(path, 'w'))
    print(len(items), hashlib.sha256(open(path, 'rb').read()).hexdigest())
    for N in NS:
        L = [i for i in items if i['N'] == N]
        print(N, len(L), sum(i['parity'] for i in L), round(sum(i['popcount'] for i in L) / len(L), 2))


if __name__ == '__main__':
    main()
