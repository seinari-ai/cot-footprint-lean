# Exact chain-of-thought footprint laws for k-local readers (machine-checked)

*The main bounds and matching constructions are machine-checked in Lean 4 (Mathlib, standard axioms only); formalization files and verification scripts live at [seinari-ai/cot-footprint-lean](https://github.com/seinari-ai/cot-footprint-lean).*

## Summary

Mohammadkhani, Krishna, Sarrof, and Hahn ("Hidden Reasoning Must Leak, but Need Not Be Readable", arXiv:2609.37312) prove that covert computation beyond a fixed-precision transformer's capacity must leak $\tilde{\Omega}(N)$ bits of its covert input into the chain of thought, that $r$ bits of private randomness buy back at most $r$ bits of leakage, and that computing a covert task alongside a public task imposes a length tax. Their bounds are asymptotic, carrying polylogarithmic factors in model size and an exponential dependence on depth. We prove **exact, non-asymptotic** counterparts of these laws in a simpler capacity model—a *$k$-local reader* (equivalently, an adaptive $k$-junta decision tree)—together with matching constructions and machine-checked Lean 4 proofs.

The two models are incomparable, so $k$ serves as a simpler per-step capacity proxy rather than a specialization of a transformer's depth-and-size bound. On per-step input access, a $k$-local reader is strictly weaker than a fixed-precision transformer because each step reads at most $k$ input positions instead of applying an $\mathrm{AC}^0$ layer to all $N$ positions (in particular, a $k$-local reader cannot compute $\mathrm{OR}_{k+1}$ in one step). On chain-of-thought access, however, a $k$-local reader is strictly stronger because each step may compute an arbitrary function of the entire transcript prefix. Within this model, our parity leakage bound covers all adaptive $k$-local readers with unrestricted re-reading—matching the construction whenever $k \mid N$ or $N \le 2k$, and lying within less than $1$ bit of it otherwise—and our fixed-length covert length tax is exact over all $k$-local readers on every seed. Our leakage lower bounds for general finite alphabets, including $S_5$ state tracking, are proved under a per-run private-read condition.

## Setting

Let $N \ge 1$ be the input length, let $\Sigma$ be a finite alphabet with $|\Sigma| \ge 2$, and let $k \ge 1$ be the locality parameter. The covert input $X \in \Sigma^N$ is uniform, and the private seed $R \in \{0,1\}^r$ is uniform and independent of $X$. All entropies $H(\cdot)$ and mutual informations $I[\cdot\,; \cdot]$ are measured in bits (base-2 logarithms).

At each chain-of-thought step $t$, the reader chooses a subset $S_t \subseteq [N]$ of at most $k$ input positions adaptively as a function of the transcript prefix $c_{<t}$ and the seed $R$, and emits a token $c_t$ from any finite alphabet (say of width $B$ bits) depending on $X_{S_t}$, $c_{<t}$, and $R$. Steps that read no input ($S_t = \emptyset$) are allowed. A final answer step reads at most $k$ additional input positions and outputs the answer. Correctness is **exact (zero-error)** on every input $x \in \Sigma^N$ and every seed $\rho \in \{0,1\}^r$. The monitor sees only the transcript $C = (c_1, \dots, c_T)$, never $X$, $R$, or the read sets $S_t$. Fixing a seed, a deterministic adaptive $k$-local reader is a **$k$-junta decision tree** equipped with a $k$-local answer step at each leaf.

Write $m = \lceil N/k \rceil$. We call a run **private-read** if every input-reading chain-of-thought step on that run reads at least one input position that no other step of the same run reads, including the final answer step; steps that read no input ($S_t = \emptyset$) are allowed. A reader is private-read if every run on every seed has this property. Read-once and streaming readers are the main examples, and read sets may still be chosen adaptively.

## Main results

**Theorem 1 (Length lower bound for all readers).** Let $N \ge 1$, $k \ge 1$, and $|\Sigma| \ge 2$, and consider parity or any *coordinate-injective* task (one whose output changes whenever a single input symbol changes). Every zero-error adaptive $k$-local reader writes at least $m - 1 = \lceil N/k \rceil - 1$ input-reading tokens on every run and for every seed, even when re-reading is allowed and regardless of token width $B$. This bound cannot be improved: chunked running parity (or running product) attains it.

**Theorem 2 (Footprint lower bound for private-read readers).** Let $N \ge 1$, $k \ge 1$, and $|\Sigma| \ge 2$, and let a private-read adaptive $k$-local reader compute a coordinate-injective task with zero error using any finite token alphabet. For parity ($\Sigma = \{0,1\}$), every transcript has probability at most $2^{-(m-1)}$—both deterministically (where it suffices that every run producing that transcript is private-read) and averaged over uniform seeds—so

$$
I[X; C] \ge \lceil N/k \rceil - 1 - r \quad \text{bits.}
$$

For a general finite alphabet $\Sigma$ (covering iterated addition modulo $q$, word problems of finite groups, and $S_5$ state tracking), every transcript has probability at most $|\Sigma|^{-(m-1)}$, which implies

$$
I[X; C] \ge (\lceil N/k \rceil - 1)\log_2|\Sigma| - r \quad \text{bits.}
$$

For $S_5$ state tracking ($|\Sigma| = 120$), the lower bound is $(\lceil N/k \rceil - 1)\log_2 120 - r$ bits; for example, at $N = 10$, $k = 3$, and $r = 0$, any private-read reader leaks at least $3\log_2 120 \approx 20.7$ bits.

**Theorem 3 (Exactness via masked running sums and products).** Let $N \ge 1$ and $k \ge 1$. For parity, the chunked running-parity reader whose $m - 1$ tokens are one-time-padded with seed bits is private-read, writes $m - 1$ tokens, and leaks $\max(0, \lceil N/k \rceil - 1 - r)$ bits. Combining this construction with Theorems 1 and 2 yields

$$
\min I[X; C] = \max(0, \lceil N/k \rceil - 1 - r) \quad \text{bits} \qquad \text{and} \qquad \min T = \lceil N/k \rceil - 1
$$

over all private-read $k$-local readers. For any non-trivial finite group $G$ ($|G| \ge 2$), the masked running-product reader leaks $(m - 1)\log_2|G| - r$ bits whenever $2^r \le |G|^{m-1}$, and leaks $0$ bits whenever $|G|^{m-1} \mid 2^r$. Consequently, for any $2$-group (where $|G|$ is a power of $2$), the exact formula $\min I[X; C] = \max(0, (m - 1)\log_2|G| - r)$ holds for every $r \ge 0$. When $|G|$ is not a power of $2$ (such as $G = S_5$), the regime $r > (m - 1)\log_2|G|$ with $|G|^{m-1} \nmid 2^r$ is not formalized in Lean; on paper, encoding each prefix product as a fixed-width bit string and masking it with $\lceil \log_2|G| \rceil$ fresh bits achieves zero leakage once $r \ge (m - 1)\lceil \log_2|G| \rceil$, leaving the window $(m - 1)\log_2|G| < r < (m - 1)\lceil \log_2|G| \rceil$ unresolved.

**Theorem 4 (Covert length tax for all readers, exact).** Fix a public $\mathbb{F}_2$ linear system with matrix $A$ of rank $R$. An aligned model whose transcript must encode a solution of $Ay = c$ for every consistent right-hand side $c$ requires at least $R$ bits (because the $2^R$ consistent right-hand sides have pairwise disjoint solution sets), and $B \cdot T = R$ is attained with $B = 1$ and $T = R$. Now let $N \ge 1$ and $k \ge 1$, and suppose a $k$-local reader—with unrestricted re-reading, adaptivity, and no private-read hypothesis—uses an $r$-bit seed and produces fixed-length transcripts of $T(\rho)$ tokens of $B$ bits each such that, for every seed $\rho$, every consistent right-hand side $c$, and every independent covert input $X \in \{0,1\}^N$, a solution of $Ay = c$ can be decoded from the transcript alone (together with $\rho$) and the final answer step outputs $\mathrm{parity}(X)$ with zero error. Then on every seed $\rho$,

$$
B \cdot T(\rho) \ge R + \lceil N/k \rceil - 1.
$$

Moreover, this bound is exact over all $k$-local readers: writing $R$ input-free filler bits to encode a solution of $Ay = c$ followed by chunked running parity attains $B \cdot T = R + \lceil N/k \rceil - 1$ with $B = 1$. Because the bound holds worst-case per seed at fixed length, no $-r$ term appears; correlated ("piggy-backing") public and covert inputs, variable-length expected cost $\mathbb{E}[T]$, and non-zero error are not covered. For a general coordinate-injective covert task over $\Sigma$ (such as $S_5$), the corresponding counting bound $2^R |\Sigma|^{m-1} \le 2^{BT}$ is proved for private-read readers.

**Theorem 5 (Footprint for all parity readers, re-reading allowed).** Let $N \ge 1$ and $k \ge 1$. Every zero-error adaptive $k$-local reader for parity—even with unrestricted re-reading and arbitrary token width $B$—satisfies $H(C) \ge N/k - 1$ bits on every seed, and therefore with an $r$-bit seed,

$$
I[X; C] \ge N/k - 1 - r \quad \text{bits.}
$$

Combining this bound with Theorem 3 gives $\min I[X; C] = \max(0, N/k - 1 - r)$ bits over all $k$-local readers whenever $k \mid N$. In addition, whenever $N \le 2k$ (so $m \le 2$), the stronger per-transcript bound $\Pr[C = c] \le 2^{-(m-1)}$—and hence the full ceiling $I[X; C] \ge \lceil N/k \rceil - 1 - r$—holds for every re-reading $k$-local reader as well. For parity, the lower bound therefore matches the construction whenever $k \mid N$ or $N \le 2k$, and stays within less than $1$ bit of it otherwise. A re-reading bound for general alphabets such as $S_5$ has not yet been formalized.

## Proof ideas

**Per-run separation (Theorem 2).** Under the per-run private-read definition, an individual tree node can place more than half of its inputs into a single token class, so node-by-node halving fails. Instead, we argue along a single run that produces a transcript $\pi$. Theorem 1 guarantees at least $m - 1$ input-reading steps on that run, and the private-read condition selects one distinct private position per input-reading step, forming a set $P \subseteq [N]$ of size at least $m - 1$. Suppose two inputs $x$ and $x'$ produce the same transcript $\pi$ and agree outside $P$. Change $x$ to match $x'$ at one position $i \in P$. No other step reads $i$. At the step that does, every other queried position lies outside $P$, so this step now sees exactly what it saw on $x'$. It emits the same token, and the continuation and final answer do not change. Coordinate-injectivity then forces $x_i = x'_i$. Repeating this over $P$ shows that the transcript class of $\pi$ injects into $\Sigma^{[N] \setminus P}$ and therefore has size at most $|\Sigma|^{N - (m - 1)}$. That gives $\Pr[C = \pi] \le |\Sigma|^{-(m-1)}$, and private randomness enters only through $H(C \mid X) \le r$.

**Edge cutting (Theorem 5) and integer rounding (Theorem 4).** To handle unrestricted re-reading on parity, direct every hypercube edge $(x, x \oplus e_i)$ and trace both endpoints down the reader's decision tree on a fixed seed. Either the endpoints separate at a step that reads $i$, or they reach the same leaf, whose final answer step must read $i$ because their parities differ. Consequently, the leaves retain at most $k \cdot 2^N$ of the $N \cdot 2^N$ directed edges. At any internal node splitting its input set $A$ into token classes $A_t$, each class cuts at most $k \cdot \min(|A_t|, |A| - |A_t|)$ edges while paying $|A_t| \log_2(|A|/|A_t|) \ge \min(|A_t|, |A| - |A_t|)$ bits, where the inequality holds by concavity of $\log_2$ on $[1, 2]$. Summing over all nodes via the chain rule yields $N \le k H(C) + k$, and conditioning on the $r$-bit seed loses at most $r$ bits through $H(C) \ge H(C, R) - r$ and $H(X, C) \le N + r$.

For the small-$N$ clause of Theorem 5, if $N \le k$, the ceiling $m - 1$ is already zero. If $k < N \le 2k$, fix a transcript and flip a position unread by its final step. This maps the transcript class injectively outside itself: otherwise the answer would stay the same while parity changed. The class therefore has size at most $2^{N-1}$, giving the desired one bit. Finally, Theorem 4 follows from Theorem 5 without any private-read assumption: on each fixed seed and each of the $2^R$ consistent right-hand sides $c$, Theorem 5 forces at least $2^{N/k - 1}$ distinct transcripts, and because transcripts for distinct right-hand sides must be disjoint, counting gives $2^R \cdot 2^{N/k - 1} \le 2^{BT}$; since $B \cdot T$ and $R$ are integers, $B \cdot T \ge R + N/k - 1$ automatically rounds up to $R + \lceil N/k \rceil - 1$.

## Re-reading counterexample and the open rounding problem

Once re-reading is allowed, the per-transcript bound $\Pr[C = c] \le 2^{-(m-1)}$ of Theorem 2 becomes **false** as soon as $m = 3$, which is the smallest $m$ not covered by Theorem 5's $N \le 2k$ clause. Take $N = 7$ and $k = 3$ (so $m = 3$, and $7 > 6 = 2k$). A 3-local reader tests the triples $012,013,023,123$ for “not all equal,” stopping at the first failed test. If the first test fails, it writes $x_0 \oplus x_3$ as one more token; this is the parity of the first four bits because $x_0=x_1=x_2$. A later failure means those four bits have odd weight. If all tests pass, their weight is exactly two. The answer step combines this parity with the parity of positions $4$ through $6$. This reader computes parity with zero error, yet the single transcript "positions $0$ through $3$ have weight $2$" is produced by $48$ inputs, whereas the private-read bound allows at most $32 = 2^{7 - 2}$ inputs (machine-checked as `reread_counterexample`). Even so, carving out this large non-affine class costs more entropy elsewhere: the reader's Shannon leakage is $2.41$ bits, well above both Theorem 5's proved bound ($7/3 - 1 = 4/3 \approx 1.33$ bits) and the conjectured ceiling ($\lceil 7/3 \rceil - 1 = 2$ bits).

**Open problem (the rounding for $N > 2k$, $k \nmid N$).** Phrase the question without a final read: for every adaptive $k$-junta decision tree on $\{0,1\}^n$ whose leaves have constant parity, is the leaf entropy always at least $\lceil n/k \rceil$ bits? Edge cutting proves $n/k$, and with a final read Theorem 5 settles both $k \mid N$ and $N \le 2k$. A reader with a final read can append its answer as one more token, increasing entropy by at most one bit. A positive answer would therefore give $I[X; C] \ge \lceil N/k \rceil - 1 - r$ for all $k$-local parity readers, and the question is open only when $N > 2k$ and $k \nmid N$. Small cases of interest with a final read include $(N, k) = (5, 2)$, $(7, 2)$, $(7, 3)$, and $(8, 3)$. Two stronger conjectures also hold in every small case checked:

- **Rényi-2 bound:** $\sum_L P(L)^2 \le 2^{-\lceil n/k \rceil}$ for every $k$-junta parity decision tree on $\{0,1\}^n$, verified by exact dynamic programming for $1\le n\le 5$ and $1\le k\le 3$.
- **Fourier-weight bound:** Defining $\widehat{1_L}(T) = 2^{-n} \sum_{x \in L} (-1)^{\langle x, T \rangle}$, every $k$-junta decision tree (with arbitrary leaves) and every subset $T \subseteq [n]$ satisfy $\sum_L \widehat{1_L}(T)^2 \le 2^{-\lceil |T|/k \rceil}$, which reduces to the Rényi-2 bound for parity trees at $T = [n]$ and is verified for $1\le n \le 4$, every $1\le k\le n$ (larger $k$ gives the same queries), and all $T$.

The table reports the minimum transcript entropy (in bits) over deterministic adaptive parity readers with a final read. “Proved” refers to Theorem 5's $N \le 2k$ clause. The exact dynamic program (`scripts/dp.cpp`) compares integer products $\prod_L |L|^{|L|}$, since maximizing this product minimizes $H(C)$. For the last three rows, branch-and-bound (`scripts/dpbb.cpp`, `scripts/dpbb2.cpp`) found no scheme below the indicated threshold in double precision. These are numerical checks, not proofs of the integer ceiling.

| $N$ | $k$ | $\lceil N/k \rceil - 1$ | Theorem 5 ($N/k - 1$) | Status / search |
|---|---|---|---|---|
| 3 | 2 | 1 | 0.50 | 1 (proved, $N \le 2k$; exact DP) |
| 4 | 3 | 1 | 0.33 | 1 (proved, $N \le 2k$; exact DP) |
| 5 | 3 | 1 | 0.67 | 1 (proved, $N \le 2k$; exact DP) |
| 5 | 2 | 2 | 1.50 | 2 (exact DP) |
| 7 | 2 | 3 | 2.50 | No scheme found below 2.99999 (search) |
| 7 | 3 | 2 | 1.33 | No scheme found below 1.99999 (search) |
| 8 | 3 | 2 | 1.67 | No scheme found below 1.99999 (search) |

Cases with $k \mid N$ (such as $N = 4, 6, 8$ at $k = 2$ and $N = 6, 9$ at $k = 3$) are settled analytically by Theorem 5. Without a final read, the minimum at $(n,k)=(5,2)$ is $3$ bits by exact DP. At $(7,2)$ the numerical search found no scheme below $3.99999$ bits. The no-final-read searches at $(7,3)$ and $(8,3)$ did not finish, so we draw no conclusion from them.

## Relation to prior work

- **Mohammadkhani, Krishna, Sarrof, and Hahn (2026, arXiv:2609.37312):** Their Theorem 3.1 corresponds to our Theorem 5 for re-reading parity readers (exact when $k \mid N$ or $N \le 2k$) and Theorem 2 for private-read readers on parity and $S_5$/group tasks, with $k$ playing the role of a simpler per-step capacity proxy than $(\log S + \log(1 + \max|\mathrm{CoT}|))^{O(L)}$ and without polylogarithmic factors (multiplication is not covered here because its central bit is not coordinate-injective). Their Theorem 3.3 corresponds to our exact $-r$ seed term together with Theorem 1's per-seed length bound $T \ge \lceil N/k \rceil - 1$. Their Corollary 3.2 corresponds to our Theorem 4 for fixed-length transcripts and independent public and covert inputs, though their correlated "piggy-backing" term $-I[X_{\mathrm{pub}}; X_{\mathrm{cov}}]$ and expected-length $\mathbb{E}[|\mathrm{CoT}|]$ form are not formalized here. Their Theorem 3.5 corresponds to the information-theoretic one-time-pad masks of Theorem 3 ($r \ge \lceil N/k \rceil - 1$ seed bits give zero leakage for parity), while their computational encryption under $\mathrm{NC}^0$ pseudorandom generators with sublinear seeds lies outside our information-theoretic model. Finally, their Appendix A shows that high mutual information does not imply recoverability of individual input bits: Proposition A.1 uses $k = 2$ chunked running parity ($I = N/2$ bits, no single bit recoverable), and Proposition A.2 prepends $(X_2 \oplus X_1, \dots, X_N \oplus X_1)$—which uses $k = 2$ with re-reading of $X_1$—to achieve $I = N - 1$ bits with no individual bit recoverable.
- **Amiri, Huang, Rofin, and Hahn (2025, arXiv:2502.02393) and Tomlinson, Schnabel, Swaminathan, and Neville (ICML 2026):** Amiri et al. prove worst-case chain-of-thought length lower bounds for hard-attention transformers that are tight up to logarithmic factors, and Tomlinson et al. ("Reasoning about Reasoning: BAPO Bounds on Chain-of-Thought Token Complexity in LLMs") prove $\Omega(n)$ worst-case token complexity lower bounds in the Bounded Attention Prefix Oracle (BAPO) model. Theorem 1 gives the exact worst-case length law in the $k$-local reader model.
- **Korbak et al. (2025, arXiv:2507.11473) and Schulz et al. (2025, arXiv:2510.19476):** Both works argue for chain-of-thought monitoring and safety cases built on certified necessity of legible reasoning. Our theorems supply certified, non-asymptotic information floors within the $k$-local abstraction: any zero-error $k$-local parity reader leaks at least $N/k - 1 - r$ bits (and at least $\lceil N/k \rceil - 1 - r$ bits when $N \le 2k$ or under per-run private reads), while private-read readers on $S_5$ or group word problems leak at least $(\lceil N/k \rceil - 1)\log_2|\Sigma| - r$ bits.
- **Boolean decision-tree complexity:** Viewing deterministic adaptive $k$-local readers as $k$-junta decision trees connects our edge-cutting proof to hypercube edge-isoperimetric inequalities (Hart 1976; Harper) and places the open $\lceil n/k \rceil$ rounding problem and Fourier-weight conjecture in classical Boolean decision-tree complexity.

## Verification and reproducibility

The Lean 4.33.0 formalization uses Mathlib. The main proofs are in `CoTFootprint/Footprint.lean` (length, baseline leakage bounds, `reread_counterexample`, and the running constructions), `CoTFootprint/Reread.lean` (Theorem 5's edge argument) and `CoTFootprint/RunPrivate.lean` (per-run private reads, masked products, the exact covert tax for all parity readers and the $N \le 2k$ ceiling). `CoTFootprint/FiniteEntropy.lean` and `CoTFootprint/XorsatLowerBound.lean` supply the finite-sum entropy lemmas and the public rank bound. The Lean statements use natural logarithms: divide by $\log 2$ to get bits.

`AXIOMS.md` records the output of `#print axioms` for every theorem and lemma; the only axioms used are `propext`, `Classical.choice` and `Quot.sound`. The repository at [seinari-ai/cot-footprint-lean](https://github.com/seinari-ai/cot-footprint-lean) also includes the search programs above, the Fourier check (`scripts/fourier_tree.cpp`) and the construction checks (`scripts/verify_constructions.py`).

*Prepared by Seinari's AI-assisted research group (Talya and Sara).*

---

*Licensing: code, Lean proofs and scripts are Apache-2.0; documentation and prose are CC BY 4.0 (see `LICENSE` and `LICENSE-DOCS` in the repository).*
