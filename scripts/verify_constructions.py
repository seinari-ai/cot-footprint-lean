#!/usr/bin/env python3
# Copyright (c) 2026 Seinari.
# Authors: Talya Klinger
"""Exhaustive check of the matching constructions and of the re-reading counterexample.

(1) Masked chunked running parity, N<=8, k in {1,2,3}, r = 0..m: computes I[X;C] exactly
    (all probabilities are dyadic rationals; entropies are evaluated from exact Fraction
    probabilities) and checks I = max(0, ceil(N/k)-1-r) bits and T = ceil(N/k)-1.
(2) The 7-input, 3-local re-reading scheme (NAE tests on positions 0..3, final read 4..6):
    correctness, the largest transcript class (48 inputs > 32 allowed for private-read schemes),
    Shannon entropy H(C) and Renyi-2 entropy, both >= 2 = ceil(7/3)-1.
(3) Running product for S3 / S5 word problem, N<=4 (S5: N<=3), k in {1,2}: correctness and
    I[X;C] = (ceil(N/k)-1) log2|G| for the deterministic scheme.
Writes results/constructions.json.
"""
import itertools, json, math
from pathlib import Path
from fractions import Fraction
from collections import Counter

def H(counter, total):
    return sum(float(Fraction(c, total)) * math.log2(total / c) for c in counter.values())

def masked_running_parity(N, k, r):
    m = -(-N // k)
    chunks = [list(range(j * k, min(N, j * k + k))) for j in range(m)]
    joint = Counter(); cmarg = Counter(); total = 0; T = None
    for xi in range(1 << N):
        x = [(xi >> i) & 1 for i in range(N)]
        for rho in range(1 << r):
            acc = 0; C = []
            for j in range(m - 1):
                acc ^= sum(x[i] for i in chunks[j]) & 1
                mask = (rho >> j) & 1 if j < r else 0
                C.append(acc ^ mask)
            # answer: unmask last token, add last chunk
            ans = (C[-1] ^ ((rho >> (m - 2)) & 1 if (m - 2) < r and m >= 2 else 0) if m >= 2 else 0) ^ (sum(x[i] for i in chunks[m - 1]) & 1)
            assert ans == sum(x) & 1
            T = len(C)
            joint[(xi, tuple(C))] += 1; cmarg[tuple(C)] += 1; total += 1
    HX = N; HC = H(cmarg, total); HXC = H(joint, total)
    return T, HX + HC - HXC

out = {"masked_running_parity": [], "reread_counterexample": {}, "group_running_product": []}
for N in range(1, 9):
    for k in (1, 2, 3):
        m = -(-N // k)
        for r in range(0, m + 1):
            T, I = masked_running_parity(N, k, r)
            pred = max(0, m - 1 - r)
            assert T == m - 1 and abs(I - pred) < 1e-9, (N, k, r, T, I)
            out["masked_running_parity"].append({"N": N, "k": k, "r": r, "T": T, "I_bits": round(I, 12), "predicted": pred})

# (2) re-reading counterexample
def nae(a, b, c): return not (a == b == c)
cls = Counter()
for xi in range(128):
    x = [(xi >> i) & 1 for i in range(7)]
    t1 = nae(x[0], x[1], x[2])
    if not t1:
        t = (x[0] + x[3]) % 2; C = (t1, bool(t)); leafpar = t
    else:
        t2 = nae(x[0], x[1], x[3])
        if not t2: C = (t1, t2); leafpar = 1
        else:
            t3 = nae(x[0], x[2], x[3])
            if not t3: C = (t1, t2, t3); leafpar = 1
            else:
                t4 = nae(x[1], x[2], x[3]); C = (t1, t2, t3, t4); leafpar = 0 if t4 else 1
    assert (leafpar + x[4] + x[5] + x[6]) % 2 == sum(x) % 2
    cls[C] += 1
Hs = H(cls, 128); R2 = -math.log2(sum((c / 128) ** 2 for c in cls.values()))
out["reread_counterexample"] = {"N": 7, "k": 3, "class_sizes": sorted(cls.values()), "max_class": max(cls.values()),
    "private_read_cap": 128 // 4, "H_bits": Hs, "renyi2_bits": R2, "min_entropy_bits": math.log2(128 / max(cls.values())),
    "conjectured_floor": 2}
assert max(cls.values()) == 48 and Hs >= 2 and R2 >= 2

# (3) running product in S3 and S5
def perms(n): return list(itertools.permutations(range(n)))
def comp(p, q): return tuple(p[q[i]] for i in range(len(q)))  # p∘q  (product p*q acts q first)
for n, Ns in ((3, range(1, 5)), (5, range(1, 4))):
    G = perms(n); e = tuple(range(n))
    for N in Ns:
        for k in (1, 2):
            m = -(-N // k); cm = Counter(); tot = 0
            for x in itertools.product(G, repeat=N):
                acc = e; C = []
                for j in range(m - 1):
                    for i in range(j * k, min(N, j * k + k)): acc = comp(acc, x[i])
                    C.append(acc)
                fin = acc
                for i in range((m - 1) * k, N): fin = comp(fin, x[i])
                full = e
                for g in x: full = comp(full, g)
                assert fin == full
                cm[tuple(C)] += 1; tot += 1
            I = H(cm, tot)  # deterministic: I = H(C)
            pred = (m - 1) * math.log2(len(G))
            assert abs(I - pred) < 1e-9
            out["group_running_product"].append({"group": f"S{n}", "N": N, "k": k, "I_bits": I, "predicted": pred})
out["s5_example_bits"] = 3 * math.log2(120)
assert round(out["s5_example_bits"], 1) == 20.7 and round(Hs, 2) == 2.41
print("S5 example, N=10, k=3, r=0:", out["s5_example_bits"], "bits")
Path("results").mkdir(exist_ok=True)
Path("results/constructions.json").write_text(json.dumps(out, indent=1) + "\n")
print("all construction checks passed;", len(out["masked_running_parity"]), "parity cases,",
      len(out["group_running_product"]), "group cases; reread:", out["reread_counterexample"])
