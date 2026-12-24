# Chain-of-thought footprints for k-local readers

How much information must a transcript reveal about the input to a computation? This Lean 4 project studies readers that can inspect at most **k input positions per token**, with unrestricted access to the preceding transcript. The final answer also gets one k-local read, which the monitor does not see. This is a decision-tree model, not a theorem about transformers.

For example, take seven uniform bits and a reader that can inspect three bits at a time. Writing the running parity after each of the first two chunks leaks two bits. An adaptive reader can make one transcript occur on **48 of 128** inputs, rather than the 32 one might expect from this construction. That reader still leaks about 2.41 bits on average. The distinction between the size of a single transcript class and the entropy of the whole transcript matters.

## Write-up and companion experiments

- **[WRITEUP.md](WRITEUP.md)** — Full exposition of the machine-checked $k$-local chain-of-thought footprint laws (Theorems 1–5), small-case exact DP and branch-and-bound checks, open rounding questions, and relation to prior work.
- **[covert-capacity/REPORT.md](covert-capacity/REPORT.md)** — Companion evaluation centered on **Qwen3-4B** as the primary open-weight experiment (with Qwen3-0.6B/1.7B scaling) plus hosted sanity checks on **Claude Haiku** and **Gemini 4 Neon High**, testing whether models solve a public linear system and covert parity without exposing the register; includes pre-registration, independent audit, post-audit reanalysis, scripts, and compact summaries ([covert-capacity/](covert-capacity/README.md)).

## Results

Write `M = ⌈N/k⌉ − 1` for positive `N, k`. The input is uniform; an independent private seed has `r` uniform bits. Correctness is required for every input and seed. The monitor sees the transcript, not the read sets, seed or answer. Bounds below are in bits; the formalization uses natural logarithms, so one bit is `Real.log 2`.

- **Length.** A task whose output changes under any single-symbol change needs at least `M` input-reading tokens on every run. Chunked parity and group products meet the bound.
- **Private reads.** On each run, every input-reading token must read some position that no other step on that run reads, including the answer step. Input-free tokens are allowed. For coordinate-injective tasks over a finite alphabet of size `q ≥ 2`, each transcript has probability at most `q^(−M)` and leakage is at least `M log₂ q − r`. For parity the minimum is `max(0, M − r)`. Masked group products attain the lower bound when `2^r ≤ q^M`, and attain zero when `q^M` divides `2^r`. This covers every seed length for groups of power-of-two order.
- **Unrestricted re-reading.** For parity the lower bound is `N/k − 1 − r`. The minimum equals `max(0, M − r)` when `k` divides `N` or `N ≤ 2k`. Whether the ceiling holds in general is open; the per-transcript version fails at `(N, k) = (7, 3)`.
- **Public and covert tasks.** Suppose a fixed-length transcript of `T` tokens of `B` bits must also encode a solution of a public binary linear system of rank `R`. The public decoder may know the seed. For every consistent right-hand side paired with every covert parity input, the exact minimum budget is `B·T = R + M`, even with re-reading. The bound holds separately on each seed; it is not an expected-length statement.

## Build and inspect

With [elan](https://lean-lang.org/install/) installed, run from the repository root:

```sh
lake exe cache get
lake --wfail build
lake env lean AxiomCheck.lean
```

`lean-toolchain` pins Lean 4.33.0. The Lake manifest locks Mathlib and its dependencies. Import `CoTFootprint` for the whole library. [AXIOMS.md](AXIOMS.md) records the output for all 192 named theorems and lemmas.

Names below are relative to the `CoTFootprint` namespace.

| Module | Where to start |
| --- | --- |
| [Footprint](CoTFootprint/Footprint.lean) | `Scheme`, `GScheme`, `GScheme.length_lower_bound`, `runningParity_spec`, `runningParity_mutualInfo`, `runningProduct_spec`, `reread_counterexample` |
| [Reread](CoTFootprint/Reread.lean) | `Scheme.edge_entropy`, `Scheme.ent_lower_bound`, `mutualInfo_lower_bound_reread` |
| [RunPrivate](CoTFootprint/RunPrivate.lean) | `GScheme.run_separation`, `GScheme.mutualInfo_lower_bound_run`, `runPrivate_leakage_exact`, `runningProductMasked_exact`, `runningProductMasked_exact_zero`, `mutualInfo_lower_bound_reread_small`, `xorsat_covert_parity_tax_exact_all`, `xorsat_covert_parity_tax_seeded` |
| [FiniteEntropy](CoTFootprint/FiniteEntropy.lean) | `FiniteEntropy.H`, `FiniteEntropy.mi`, `FiniteEntropy.cmi_nonneg` |
| [XorsatLowerBound](CoTFootprint/XorsatLowerBound.lean) | `XorsatLowerBound.xorsat_cot_rank_lower_bound`, `XorsatLowerBound.xorsat_cot_rank_exact` |

`RunPrivate` is the per-run condition above. The earlier `PrivateRead` definition in `Footprint` requires a position avoided by **all** descendant branches. Do not substitute it for `RunPrivate` when checking the general result.

## Reproduce the small cases

The checks below are separate from the Lean proofs. They use Python 3 (standard library) and GNU C++17 on a 64-bit system. Run the following blocks in order from the repository root. The larger searches can take several minutes each.

```bash
mkdir -p results
for f in dp dpbb dpbb2 fourier_tree; do
  g++ -std=c++17 -O3 -march=native "scripts/$f.cpp" -o "results/$f"
done
python3 scripts/verify_constructions.py
```

The Python check enumerates 95 masked parity and 14 group-product cases. It writes `results/constructions.json`. The seven-bit example has class sizes `16,16,16,16,16,48` and entropy `2.4056390622` bits. The ten-symbol, three-local example for the permutation group on five letters gives `3 log₂ 120 ≈ 20.72` bits without a seed.

### Exact dynamic programs

A state is the set of inputs consistent with a transcript prefix. The search tries every binary split of the observed patterns on a read set. A smaller read can ignore positions, and a multi-valued token can be simulated by successive binary queries on the same set without changing the leaf probabilities. A state is terminal if parity is constant, or, when a final read is allowed, if some read set determines parity on that state.

`dp` takes `N k final_read objective canonicalize_permutations`. For objective `0` it maximizes the integer product of `s^s` over leaf sizes `s`, equivalent to minimizing Shannon entropy. For `1` it maximizes the sum of their squares, equivalent to maximizing collision probability. The program checks the predicted optimum before converting to decimal. `fourier_tree` allows arbitrary leaves and takes the subset `T` as a bit mask.

```bash
set -e
for args in '3 2 1' '4 3 1' '5 3 1' '5 2 1' '5 2 0'; do
  results/dp $args 0 1
done
for n in 1 2 3 4 5; do
  for k in 1 2 3; do results/dp "$n" "$k" 0 1 1; done
done
for n in 1 2 3 4; do
  for ((k=1; k<=n; k++)); do
    for ((t=0; t<(1<<n); t++)); do results/fourier_tree "$n" "$k" "$t"; done
  done
done
```

The five Shannon minima in order are `1, 1, 1, 2, 3` bits. All 15 collision maxima equal `2^(−⌈n/k⌉)`. All 98 Fourier checks attain the proposed maximum after normalization by `4^n`, including the empty subset. These finite checks do not prove the conjectures for larger parameters.

### Numerical branch-and-bound searches

```bash
results/dpbb  7 2 1 2.99999
results/dpbb2 7 3 1 1.99999
results/dpbb2 8 3 1 1.99999
results/dpbb2 7 2 0 3.99999
```

The arguments are `N k final_read target`. Each run returns `scheme_below_target_exists: false`. The search uses double precision and a comparison tolerance of `1e−10`; `result` equal to `target` means no better scheme was found, **not** an exact minimum. `dpbb2` also exploits root symmetry and partial coordinate canonicalization.

For pruning, a free coordinate is one whose flip preserves the current set. Conditioning on all other coordinates leaves a uniform cube of dimension `f`, the number of free coordinates. Its parity problem supplies a lower bound. The code uses the edge bound, the one-bit bound for positive `f ≤ k` without a final read, the small-input theorem with a final read, and the `k = 2` ceiling for `f ≤ 5` from the exact cases above and the divisible cases. In particular the eight-bit search does not assume the conjectured seven-bit optimum.


## License

- **Code, Lean 4 proofs, verification scripts and build configuration** ([LICENSE](LICENSE)): Apache License, Version 2.0.
- **Documentation and prose** (`README.md`, `WRITEUP.md`, `AXIOMS.md`, `covert-capacity/*.md`, and other `*.md` notes) ([LICENSE-DOCS](LICENSE-DOCS)): Creative Commons Attribution 4.0 International (CC BY 4.0).

---

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

Copyright (c) 2026 Seinari Research. Authors: Talya and Sara.
