/-
Copyright (c) 2026 Seinari.
Authors: Talya Klinger
-/
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin
import CoTFootprint.FiniteEntropy
import CoTFootprint.XorsatLowerBound

/-!
# Exact chain-of-thought footprint law for a `k`-local reader

**Model.** The covert input is `x : Fin N → ZMod 2` (uniform). A deterministic CoT scheme is a
tree (`Scheme`): an internal node reads a set `S` of input positions (`|S| ≤ k`, "k hard-attention
reads"), emits a token `f x` that depends only on `x` restricted to `S` (and, through the tree
position, on all earlier tokens), and continues in the subtree indexed by that token; a leaf is the
answer step, which reads one more set of `≤ k` positions. Hence the read set of every step is an
arbitrary function of the transcript so far (fully adaptive), and tokens may have any finite
alphabet (`B`-bit tokens are `Tok = Fin (2 ^ B)`). A private seed `R` is handled by a *family* of
schemes indexed by the seed (the monitor sees only the transcript).

Write `m := ⌈N / k⌉` (`= (N + k - 1) / k`).

## Main results

Parity (`F(x) = ∑ i, x i`, inputs `Fin N → ZMod 2`), namespace `Scheme`:

* `Scheme.length_lower_bound`, `Scheme.length_ceil` (**all** schemes, re-reading allowed): every run
  of a correct `k`-local scheme emits `T ≥ m - 1` tokens; with private randomness this holds for
  every seed (randomness cannot shorten the CoT).
* `Scheme.fiber_card_mul_le`, `Scheme.transcript_fiber_le` (**tree-uniform private-read** schemes:
  each CoT node reads a position read by neither its ancestors nor its descendants; see `CoTFootprint.RunPrivate`
  for the weaker per-run hypothesis): every transcript `π` comes from at most
  `2 ^ N / 2 ^ |π|` inputs, so it has probability `≤ 2 ^ -(m - 1)` (min-entropy `≥ m - 1` bits),
  for every token alphabet.
* `mutualInfo_lower_bound`: with a uniform private seed of `r` bits, `I[X; C] ≥ (m - 1 - r) · log 2`
  (natural log, i.e. `m - 1 - r` bits).
* `runningParity_spec`, `runningParity_mutualInfo`: the chunked running-parity scheme with one-time-pad
  masks drawn from the seed is `k`-local, private-read, correct, emits exactly `m - 1` tokens, and
  leaks exactly `I[X; C] = max(0, m - 1 - r) · log 2`. So the law is exact:
  `min I[X; C] = max(0, ⌈N/k⌉ - 1 - r)` bits and `min T = ⌈N/k⌉ - 1`.
* `reread_counterexample`: for schemes that **re-read** positions the per-transcript law is false: a
  correct `3`-local scheme on `N = 7` has a transcript produced by `48 > 32` inputs. (Its Shannon
  entropy `2.41` still exceeds `m - 1 = 2`; the average law for re-reading schemes is verified by
  exhaustive search for small `N` and is **open** in general.)

General alphabets and tasks (`GScheme`): any task that changes whenever one input symbol changes
(parity, iterated addition mod `q`, word problems of finite groups, `S5` state tracking):

* `GScheme.length_lower_bound`, `GScheme.transcript_fiber_le`: `≥ m - 1` input-reading steps, and
  every transcript has probability `≤ |Σ| ^ -(m - 1)` for private-read readers.
* `GScheme.mutualInfo_lower_bound`, `s5_mutualInfo_lower_bound`:
  `I[X; C] ≥ (m - 1) · log |Σ| - r · log 2`; for `S5`, `(m - 1) · log 120 - r · log 2`.
* `runningProduct_spec`, `runningProduct_mutualInfo`: the running-product reader attains
  `I[X; C] = (m - 1) · log |G|` exactly for every finite group `G` (deterministic).
* `GScheme.covert_length_tax`, `xorsat_covert_length_tax`, `xorsat_covert_parity_tax` (on top of
  `XorsatLowerBound.xorsat_cot_rank_exact`): a reader that must also write a solution of a public `𝔽₂`
  system of rank `R` into its CoT (which costs exactly `B · T = R` for the aligned model) and
  privately computes covert parity on `N` bits needs `B · T ≥ R + ⌈N/k⌉ - 1`.
-/

open Finset
-- Keep the same typeclass parameters across each family of lemmas, including
-- the elementary cases whose proofs do not need all the instances.
set_option linter.unusedSectionVars false

open scoped Classical

namespace CoTFootprint

variable {N : ℕ}

/-- inputs -/
abbrev Inp (N : ℕ) := Fin N → ZMod 2

/-- the parity task -/
def parity (x : Inp N) : ZMod 2 := ∑ i, x i

/-- flip one input bit -/
def flip (x : Inp N) (i : Fin N) : Inp N := Function.update x i (x i + 1)

lemma flip_apply_self (x : Inp N) (i : Fin N) : flip x i i = x i + 1 := by simp [flip]

lemma flip_apply_ne (x : Inp N) {i j : Fin N} (h : j ≠ i) : flip x i j = x j := by
  simp [flip, Function.update_of_ne h]

lemma zmod2_add_one_add_one (a : ZMod 2) : a + 1 + 1 = a := by
  rw [add_assoc]; have : (1 : ZMod 2) + 1 = 0 := by decide
  rw [this, add_zero]

lemma flip_flip (x : Inp N) (i : Fin N) : flip (flip x i) i = x := by
  funext j
  by_cases h : j = i
  · subst h; rw [flip_apply_self, flip_apply_self, zmod2_add_one_add_one]
  · rw [flip_apply_ne _ h, flip_apply_ne _ h]

lemma flip_injective (i : Fin N) : Function.Injective (fun x : Inp N => flip x i) := by
  intro x y h; have := congrArg (fun z => flip z i) h; simp only [flip_flip] at this; exact this

lemma parity_flip (x : Inp N) (i : Fin N) : parity (flip x i) = parity x + 1 := by
  unfold parity
  rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ (mem_univ i)]
  rw [flip_apply_self]
  have : ∑ j ∈ univ.erase i, flip x i j = ∑ j ∈ univ.erase i, x j :=
    Finset.sum_congr rfl (fun j hj => flip_apply_ne x (Finset.ne_of_mem_erase hj))
  rw [this]; ring

lemma parity_flip_ne (x : Inp N) (i : Fin N) : parity (flip x i) ≠ parity x := by
  rw [parity_flip]; intro h
  have h2 : (1 : ZMod 2) = 0 := by
    have := congrArg (fun a => a - parity x) h; simp at this
  exact absurd h2 (by decide)

/-- `f` depends only on the input positions in `S` -/
def DependsOn (S : Finset (Fin N)) {β : Type*} (f : Inp N → β) : Prop :=
  ∀ x y : Inp N, (∀ i ∈ S, x i = y i) → f x = f y

lemma DependsOn.flip_eq {S : Finset (Fin N)} {β : Type*} {f : Inp N → β} (h : DependsOn S f)
    (x : Inp N) {i : Fin N} (hi : i ∉ S) : f (flip x i) = f x :=
  h _ _ (fun j hj => flip_apply_ne x (j := j) (fun e => hi (e ▸ hj)))

/-- A deterministic `k`-local CoT scheme (adaptive: the read set and token map of each step are
chosen by the position in the tree, i.e. by the transcript so far). -/
inductive Scheme (N : ℕ) (Tok : Type) where
  /-- answer step: reads `S`, outputs `g x` -/
  | answer (S : Finset (Fin N)) (g : Inp N → ZMod 2) : Scheme N Tok
  /-- CoT step: reads `S`, emits token `f x`, continues in `next (f x)` -/
  | step (S : Finset (Fin N)) (f : Inp N → Tok) (next : Tok → Scheme N Tok) : Scheme N Tok

namespace Scheme

variable {Tok : Type}

/-- the final answer -/
def eval : Scheme N Tok → Inp N → ZMod 2
  | answer _ g, x => g x
  | step _ f nx, x => eval (nx (f x)) x

/-- the visible chain of thought (list of emitted tokens) -/
def transcript : Scheme N Tok → Inp N → List Tok
  | answer _ _, _ => []
  | step _ f nx, x => f x :: transcript (nx (f x)) x

/-- all positions read on the run of `x` (including the answer step) -/
def pathReads : Scheme N Tok → Inp N → Finset (Fin N)
  | answer S _, _ => S
  | step S f nx, x => S ∪ pathReads (nx (f x)) x

/-- `k`-locality: every step reads at most `k` positions and depends only on them -/
def Local (k : ℕ) : Scheme N Tok → Prop
  | answer S g => S.card ≤ k ∧ DependsOn S g
  | step S f nx => S.card ≤ k ∧ DependsOn S f ∧ ∀ t, Local k (nx t)

/-- the scheme never reads position `i` -/
def Avoids (i : Fin N) : Scheme N Tok → Prop
  | answer S _ => i ∉ S
  | step S _ nx => i ∉ S ∧ ∀ t, Avoids i (nx t)

/-- **Private-read** schemes: every CoT step reads some position that was not read before on the
run (`∉ Q`, the positions read by its ancestors) and is never read again below it. Read-once
(streaming) readers are the main example. The answer step is unrestricted. -/
def PrivateRead : Finset (Fin N) → Scheme N Tok → Prop
  | _, answer _ _ => True
  | Q, step S _ nx => (∃ i ∈ S, i ∉ Q ∧ ∀ t, Avoids i (nx t)) ∧ ∀ t, PrivateRead (Q ∪ S) (nx t)

/-- the scheme computes parity -/
def Computes (τ : Scheme N Tok) : Prop := ∀ x, eval τ x = parity x

lemma eval_step (S : Finset (Fin N)) (f : Inp N → Tok) (nx : Tok → Scheme N Tok) (x : Inp N) :
    eval (step S f nx) x = eval (nx (f x)) x := rfl

lemma transcript_step (S : Finset (Fin N)) (f : Inp N → Tok) (nx : Tok → Scheme N Tok)
    (x : Inp N) : transcript (step S f nx) x = f x :: transcript (nx (f x)) x := rfl

/-- flipping a position that the run never reads changes neither answer nor transcript -/
theorem flip_unread (τ : Scheme N Tok) {k : ℕ} (hL : Local k τ) (x : Inp N) (i : Fin N)
    (hi : i ∉ pathReads τ x) :
    eval τ (flip x i) = eval τ x ∧ transcript τ (flip x i) = transcript τ x := by
  induction τ with
  | answer S g =>
    exact ⟨hL.2.flip_eq x hi, rfl⟩
  | step S f nx ih =>
    simp only [pathReads, mem_union, not_or] at hi
    have hf : f (flip x i) = f x := hL.2.1.flip_eq x hi.1
    have := ih (f x) (hL.2.2 (f x)) hi.2
    refine ⟨?_, ?_⟩
    · rw [eval_step, eval_step, hf]; exact this.1
    · rw [transcript_step, transcript_step, hf, this.2]

lemma avoids_not_mem_pathReads (τ : Scheme N Tok) (i : Fin N) (h : Avoids i τ) (x : Inp N) :
    i ∉ pathReads τ x := by
  induction τ with
  | answer S g => exact h
  | step S f nx ih =>
    simp only [pathReads, mem_union, not_or]
    exact ⟨h.1, ih (f x) (h.2 (f x))⟩

/-- flipping a position the scheme never reads changes nothing -/
theorem flip_avoided (τ : Scheme N Tok) {k : ℕ} (hL : Local k τ) {i : Fin N} (h : Avoids i τ)
    (x : Inp N) : eval τ (flip x i) = eval τ x ∧ transcript τ (flip x i) = transcript τ x :=
  flip_unread τ hL x i (avoids_not_mem_pathReads τ i h x)

/-- a run reads at most `k · (T + 1)` positions -/
theorem card_pathReads_le (τ : Scheme N Tok) {k : ℕ} (hL : Local k τ) (x : Inp N) :
    (pathReads τ x).card ≤ k * ((transcript τ x).length + 1) := by
  induction τ with
  | answer S g => simpa [pathReads, transcript] using hL.1
  | step S f nx ih =>
    simp only [pathReads, transcript, List.length_cons]
    calc (S ∪ pathReads (nx (f x)) x).card ≤ S.card + (pathReads (nx (f x)) x).card :=
          card_union_le _ _
      _ ≤ k + k * ((transcript (nx (f x)) x).length + 1) := add_le_add hL.1 (ih _ (hL.2.2 _))
      _ = k * ((transcript (nx (f x)) x).length + 1 + 1) := by ring

/-- a correct scheme reads every position on every run -/
theorem pathReads_eq_univ (τ : Scheme N Tok) {k : ℕ} (hL : Local k τ) (hC : Computes τ)
    (x : Inp N) : pathReads τ x = univ := by
  by_contra hne
  obtain ⟨i, -, hi⟩ : ∃ i ∈ (univ : Finset (Fin N)), i ∉ pathReads τ x := by
    by_contra h; push Not at h; exact hne (eq_univ_of_forall (fun i => h i (mem_univ i)))
  have h1 := (flip_unread τ hL x i hi).1
  rw [hC, hC] at h1
  exact parity_flip_ne x i h1

/-- **Length law (all adaptive schemes, re-reading allowed).** `N ≤ k · (T + 1)` on every run. -/
theorem length_lower_bound (τ : Scheme N Tok) {k : ℕ} (hL : Local k τ) (hC : Computes τ)
    (x : Inp N) : N ≤ k * ((transcript τ x).length + 1) := by
  have h := card_pathReads_le τ hL x
  rwa [pathReads_eq_univ τ hL hC x, card_univ, Fintype.card_fin] at h

/-- `T ≥ ⌈N/k⌉ - 1` in natural-number form. -/
theorem length_ceil (τ : Scheme N Tok) {k : ℕ} (hk : 0 < k) (hL : Local k τ) (hC : Computes τ)
    (x : Inp N) : (N + k - 1) / k - 1 ≤ (transcript τ x).length := by
  have h := length_lower_bound τ hL hC x
  have : (N + k - 1) / k ≤ (transcript τ x).length + 1 := by
    rw [Nat.div_le_iff_le_mul_add_pred hk]
    exact le_trans (by omega : N + k - 1 ≤ N + (k - 1)) (by
      have := Nat.add_le_add_right h (k - 1); linarith [mul_comm k ((transcript τ x).length + 1)])
  omega

/-- **Halving lemma / per-transcript law for private-read schemes.** If the scheme is correct on a
set `A` of inputs that is closed under flipping any position outside `Q` (the positions read
before), then every transcript `π` is produced by at most `|A| / 2 ^ |π|` inputs of `A`. -/
theorem fiber_card_mul_le (τ : Scheme N Tok) {k : ℕ} (hL : Local k τ) :
    ∀ (Q : Finset (Fin N)) (A : Finset (Inp N)), PrivateRead Q τ →
      (∀ x ∈ A, ∀ i, i ∉ Q → flip x i ∈ A) → (∀ x ∈ A, eval τ x = parity x) →
      ∀ π : List Tok, (A.filter (fun x => transcript τ x = π)).card * 2 ^ π.length ≤ A.card := by
  induction τ with
  | answer S g =>
    intro Q A _ _ _ π
    cases π with
    | nil => simpa using card_filter_le A _
    | cons t π' =>
      have : A.filter (fun x => transcript (answer S g : Scheme N Tok) x = t :: π') = ∅ := by
        apply filter_false_of_mem; intro x _; simp [transcript]
      simp [this]
  | step S f nx ih =>
    intro Q A hP hcl hcorr π
    cases π with
    | nil =>
      have : A.filter (fun x => transcript (step S f nx) x = []) = ∅ := by
        apply filter_false_of_mem; intro x _; simp [transcript]
      simp [this]
    | cons t π' =>
      set At := A.filter (fun x => f x = t) with hAt
      have hfil : A.filter (fun x => transcript (step S f nx) x = t :: π') =
          At.filter (fun x => transcript (nx t) x = π') := by
        ext x; simp only [hAt, mem_filter, transcript_step, List.cons.injEq]
        constructor
        · rintro ⟨hx, h1, h2⟩; exact ⟨⟨hx, h1⟩, h1 ▸ h2⟩
        · rintro ⟨⟨hx, h1⟩, h2⟩; exact ⟨hx, h1, h1 ▸ h2⟩
      -- induction hypothesis on the child `t`
      have hIH := ih t (hL.2.2 t) (Q ∪ S) At (hP.2 t)
        (by
          intro x hx i hi
          simp only [hAt, mem_filter] at hx ⊢
          simp only [mem_union, not_or] at hi
          exact ⟨hcl x hx.1 i hi.1, (hL.2.1.flip_eq x hi.2).trans hx.2⟩)
        (by
          intro x hx; simp only [hAt, mem_filter] at hx
          have := hcorr x hx.1; rw [eval_step, hx.2] at this; exact this) π'
      -- halving: flipping the private position maps `At` into `A \ At`
      obtain ⟨i, hiS, hiQ, hav⟩ := hP.1
      have hhalf : At.card * 2 ≤ A.card := by
        have himg : At.image (fun x => flip x i) ⊆ A \ At := by
          intro y hy
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
          simp only [hAt, mem_filter] at hx
          refine mem_sdiff.mpr ⟨hcl x hx.1 i hiQ, ?_⟩
          intro hy'
          simp only [hAt, mem_filter] at hy'
          have e1 := hcorr _ hy'.1
          rw [eval_step, hy'.2, (flip_avoided (nx t) (hL.2.2 t) (hav t) x).1] at e1
          have e2 := hcorr x hx.1
          rw [eval_step, hx.2] at e2
          exact parity_flip_ne x i (e1.symm.trans e2)
        have hc := card_le_card himg
        rw [card_image_of_injective _ (flip_injective i), card_sdiff_of_subset (filter_subset _ _)]
          at hc
        have := card_le_card (filter_subset (fun x => f x = t) A)
        have hd : (A.filter (fun x => f x = t)).card = At.card := rfl
        omega
      rw [hfil, List.length_cons, pow_succ]
      calc (At.filter (fun x => transcript (nx t) x = π')).card * (2 ^ π'.length * 2)
          = ((At.filter (fun x => transcript (nx t) x = π')).card * 2 ^ π'.length) * 2 := by ring
        _ ≤ At.card * 2 := Nat.mul_le_mul_right 2 hIH
        _ ≤ A.card := hhalf

/-- **Per-transcript law (deterministic, private-read).** Every transcript `π` is produced by at most
`2 ^ N / 2 ^ (⌈N/k⌉ - 1)` inputs. -/
theorem transcript_fiber_le (τ : Scheme N Tok) {k : ℕ} (hk : 0 < k) (hL : Local k τ)
    (hP : PrivateRead ∅ τ) (hC : Computes τ) (π : List Tok) :
    (univ.filter (fun x => transcript τ x = π)).card * 2 ^ ((N + k - 1) / k - 1) ≤ 2 ^ N := by
  rcases (univ.filter (fun x : Inp N => transcript τ x = π)).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp [h]
  · have hlen : (N + k - 1) / k - 1 ≤ π.length := by
      rw [(mem_filter.mp hx).2.symm]; exact length_ceil τ hk hL hC x
    have h := fiber_card_mul_le τ hL ∅ univ hP (fun x _ i _ => mem_univ _)
      (fun x _ => hC x) π
    have hcard : (univ : Finset (Inp N)).card = 2 ^ N := by
      rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [hcard] at h
    calc _ ≤ (univ.filter (fun x => transcript τ x = π)).card * 2 ^ π.length :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hlen)
      _ ≤ 2 ^ N := h

end Scheme

/-! ## Shannon form with a private seed

`Ω = inputs × seeds`, seeds `ρ : Fin r → ZMod 2` (`r` private random bits), uniform law. The
monitor sees the transcript `C ω` of the scheme `τ ρ` on input `x` (padded to a finite type). -/

section Entropy

open CoTFootprint.FiniteEntropy Real

variable {Tok : Type} [Fintype Tok]

/-- sample space: input and private seed -/
abbrev Omega (N r : ℕ) := Inp N × (Fin r → ZMod 2)

lemma card_Inp : Fintype.card (Inp N) = 2 ^ N := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

lemma card_Omega (r : ℕ) : Fintype.card (Omega N r) = 2 ^ N * 2 ^ r := by
  rw [Fintype.card_prod, card_Inp, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- the uniform law on `Ω` (`X` uniform, seed uniform, independent) -/
noncomputable def unif (N r : ℕ) : Law (Omega N r) where
  p := fun _ => 1 / (Fintype.card (Omega N r) : ℝ)
  nonneg := fun _ => by positivity
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (Fintype.card (Omega N r) : ℝ) ≠ 0 := by
      rw [card_Omega]; positivity
    field_simp

/-- padded transcript (an injective code on transcripts of length `≤ D`) -/
def pad (D : ℕ) (l : List Tok) : Fin D → Option Tok := fun j => l[j.val]?

lemma pad_inj {D : ℕ} {l l' : List Tok} (h : l.length ≤ D) (h' : l'.length ≤ D)
    (e : pad D l = pad D l') : l = l' := by
  apply List.ext_getElem?
  intro n
  by_cases hn : n < D
  · exact congrFun e ⟨n, hn⟩
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- entropy of a function of the sample point is at most the entropy of the sample point -/
lemma H_le_H_id {Ω : Type*} [Fintype Ω] (L : Law Ω) {α : Type*} [Fintype α] (V : Ω → α) :
    H L V ≤ H L (fun ω => ω) := by
  have h0 := cmi_nonneg L (fun ω => ω) (fun ω => ω) V
  rw [cmi_self_left] at h0
  unfold Hc at h0
  have e : H L (fun ω => (ω, V ω)) = H L (fun ω => ω) :=
    H_congr L (fun ω ω' => ⟨fun h => (Prod.ext_iff.mp h).1, fun h => by rw [h]⟩)
  linarith

lemma pr_unif (r : ℕ) {α : Type*} [Fintype α] [DecidableEq α] (V : Omega N r → α) (a : α) :
    pr (unif N r) V a = ((univ.filter (fun ω => V ω = a)).card : ℝ) / (2 ^ N * 2 ^ r) := by
  unfold pr unif
  rw [Finset.card_filter]; push_cast; rw [Finset.sum_div]
  apply Finset.sum_congr rfl; intro ω _
  rw [card_Omega]; split_ifs <;> push_cast <;> ring

lemma H_unif_id (r : ℕ) : H (unif N r) (fun ω => ω) = (N + r) * Real.log 2 := by
  unfold H
  have hp : ∀ ω : Omega N r, pr (unif N r) (fun ω => ω) ω = 1 / (2 ^ N * 2 ^ r) := by
    intro ω; rw [pr_unif, Finset.filter_eq' univ ω]; simp
  simp only [hp, Finset.sum_const, Finset.card_univ, card_Omega, nsmul_eq_mul, negMulLog]
  push_cast
  rw [one_div, Real.log_inv, Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_pow]
  field_simp

lemma H_X (r : ℕ) : H (unif N r) (fun ω : Omega N r => ω.1) = N * Real.log 2 := by
  unfold H
  have hp : ∀ x : Inp N, pr (unif N r) (fun ω : Omega N r => ω.1) x = 1 / 2 ^ N := by
    intro x; rw [pr_unif]
    have : (univ.filter (fun ω : Omega N r => ω.1 = x)).card = 2 ^ r := by
      rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_eq_single x]
      · simp [ZMod.card]
      · intro b _ hb; simp [hb]
      · simp
    rw [this]; push_cast; field_simp
  simp only [hp, Finset.sum_const, Finset.card_univ, card_Inp, nsmul_eq_mul, negMulLog]
  push_cast
  rw [one_div, Real.log_inv, Real.log_pow]
  field_simp

/-- min-entropy bound implies Shannon bound -/
lemma H_ge_of_pr_le {Ω : Type*} [Fintype Ω] (L : Law Ω) {α : Type*} [Fintype α] (V : Ω → α)
    {q : ℝ} (hq : 0 < q) (h : ∀ ω, 0 < L.p ω → pr L V (V ω) ≤ q) : -Real.log q ≤ H L V := by
  rw [H_eq_omega]
  calc -Real.log q = ∑ ω, L.p ω * (-Real.log q) := by rw [← Finset.sum_mul, L.sum_one, one_mul]
    _ ≤ ∑ ω, L.p ω * (-Real.log (pr L V (V ω))) := by
      apply Finset.sum_le_sum; intro ω _
      rcases (L.nonneg ω).lt_or_eq with hpos | hzero
      · apply mul_le_mul_of_nonneg_left _ (L.nonneg ω)
        have hpr : 0 < pr L V (V ω) := lt_of_lt_of_le hpos (pr_le_one_aux L V ω)
        have := (Real.log_le_log_iff hpr hq).2 (h ω hpos)
        linarith
      · rw [← hzero]; simp

/-- **Randomized footprint law (private-read schemes).** With a uniform private seed of `r` bits and
any token alphabet, if every seeded scheme `τ ρ` is `k`-local, private-read and correct, then the
transcript `C` satisfies `I[X; C] ≥ (⌈N/k⌉ - 1 - r) · log 2`. -/
theorem mutualInfo_lower_bound {k r D : ℕ} (hk : 0 < k) (τ : (Fin r → ZMod 2) → Scheme N Tok)
    (hL : ∀ ρ, Scheme.Local k (τ ρ)) (hP : ∀ ρ, Scheme.PrivateRead ∅ (τ ρ))
    (hC : ∀ ρ, Scheme.Computes (τ ρ)) (hD : ∀ ρ x, (Scheme.transcript (τ ρ) x).length ≤ D) :
    (((N + k - 1) / k - 1 : ℕ) - (r : ℝ)) * Real.log 2 ≤
      mi (unif N r) (fun ω : Omega N r => ω.1)
        (fun ω : Omega N r => pad D (Scheme.transcript (τ ω.2) ω.1)) := by
  set M := (N + k - 1) / k - 1
  set C := fun ω : Omega N r => pad D (Scheme.transcript (τ ω.2) ω.1)
  -- H(C) ≥ M log 2 from the per-transcript law, seed by seed
  have hfib : ∀ (ρ : Fin r → ZMod 2) (c : Fin D → Option Tok),
      (univ.filter (fun x : Inp N => pad D (Scheme.transcript (τ ρ) x) = c)).card * 2 ^ M ≤ 2 ^ N := by
    intro ρ c
    rcases (univ.filter (fun x : Inp N => pad D (Scheme.transcript (τ ρ) x) = c)).eq_empty_or_nonempty
      with h | ⟨x0, hx0⟩
    · simp [h]
    · have hsub : univ.filter (fun x : Inp N => pad D (Scheme.transcript (τ ρ) x) = c) ⊆
          univ.filter (fun x : Inp N => Scheme.transcript (τ ρ) x = Scheme.transcript (τ ρ) x0) := by
        intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx hx0 ⊢
        exact pad_inj (hD ρ x) (hD ρ x0) (hx.trans hx0.symm)
      exact le_trans (Nat.mul_le_mul_right _ (card_le_card hsub))
        (Scheme.transcript_fiber_le (τ ρ) hk (hL ρ) (hP ρ) (hC ρ) _)
  have hprC : ∀ ω, pr (unif N r) C (C ω) ≤ 1 / 2 ^ M := by
    intro ω
    rw [pr_unif]
    have hcount : ((univ.filter (fun ω' => C ω' = C ω)).card : ℝ) =
        ∑ ρ : Fin r → ZMod 2, ((univ.filter (fun x : Inp N =>
          pad D (Scheme.transcript (τ ρ) x) = C ω)).card : ℝ) := by
      rw [Finset.card_filter]
      push_cast
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro ρ _
      rw [Finset.card_filter]; push_cast; rfl
    rw [hcount]
    have hb : ∀ ρ : Fin r → ZMod 2, ((univ.filter (fun x : Inp N =>
        pad D (Scheme.transcript (τ ρ) x) = C ω)).card : ℝ) ≤ 2 ^ N / 2 ^ M := by
      intro ρ
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast hfib ρ (C ω)
    calc (∑ ρ : Fin r → ZMod 2, ((univ.filter (fun x : Inp N =>
          pad D (Scheme.transcript (τ ρ) x) = C ω)).card : ℝ)) / (2 ^ N * 2 ^ r)
        ≤ (∑ _ρ : Fin r → ZMod 2, (2 : ℝ) ^ N / 2 ^ M) / (2 ^ N * 2 ^ r) := by
          apply div_le_div_of_nonneg_right (Finset.sum_le_sum (fun ρ _ => hb ρ)) (by positivity)
      _ = 1 / 2 ^ M := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast; field_simp
  have hHC : (M : ℝ) * Real.log 2 ≤ H (unif N r) C := by
    have := H_ge_of_pr_le (unif N r) C (q := 1 / 2 ^ M) (by positivity) (fun ω _ => hprC ω)
    rwa [one_div, Real.log_inv, neg_neg, Real.log_pow] at this
  have hHXC : H (unif N r) (fun ω => ((ω.1 : Inp N), C ω)) ≤ (N + r) * Real.log 2 := by
    rw [← H_unif_id r]; exact H_le_H_id _ _
  have hHX := H_X (N := N) r
  unfold mi
  rw [hHX]
  nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

end Entropy

/-! ## Entropy upper bounds (for tightness) -/

section EntropyUpper

open CoTFootprint.FiniteEntropy Real

/-- data processing for functions: `H(g ∘ W) ≤ H(W)` -/
lemma H_comp_le {Ω : Type*} [Fintype Ω] (L : Law Ω) {α β : Type*} [Fintype α] [Fintype β]
    (W : Ω → α) (g : α → β) : H L (fun ω => g (W ω)) ≤ H L W := by
  have h0 := cmi_nonneg L W W (fun ω => g (W ω))
  rw [cmi_self_left] at h0
  unfold Hc at h0
  have e : H L (fun ω => (W ω, g (W ω))) = H L W :=
    H_congr L (fun ω ω' => ⟨fun h => (Prod.ext_iff.mp h).1, fun h => by rw [h]⟩)
  linarith

/-- `I(A;B) ≥ 0` -/
lemma mi_nonneg {Ω : Type*} [Fintype Ω] (L : Law Ω) {α β : Type*} [Fintype α] [Fintype β]
    (A : Ω → α) (B : Ω → β) : 0 ≤ mi L A B := by
  have h0 := cmi_nonneg L A B (fun _ => ())
  unfold cmi at h0
  have e1 : H L (fun ω => (A ω, ())) = H L A := H_congr L (fun ω ω' => by simp)
  have e2 : H L (fun ω => (B ω, ())) = H L B := H_congr L (fun ω ω' => by simp)
  have e3 : H L (fun ω => (A ω, B ω, ())) = H L (fun ω => (A ω, B ω)) :=
    H_congr L (fun ω ω' => by simp)
  have e4 : H L (fun _ : Ω => ()) = 0 := by
    unfold H
    have : pr L (fun _ : Ω => ()) () = 1 := by unfold pr; simp [L.sum_one]
    simp [this]
  unfold mi; rw [e1, e2, e3, e4] at h0; linarith

/-- entropy is at most the log of the size of any set containing all values -/
lemma H_le_log_card {Ω : Type*} [Fintype Ω] (L : Law Ω) {α : Type*} [Fintype α] (V : Ω → α)
    (s : Finset α) (hs : ∀ ω, V ω ∈ s) : H L V ≤ Real.log s.card := by
  have hne : s.Nonempty := by
    by_cases hΩ : Nonempty Ω
    · obtain ⟨ω⟩ := hΩ; exact ⟨_, hs ω⟩
    · exfalso; have := L.sum_one; simp [not_nonempty_iff.mp hΩ] at this
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hne.card_pos
  have hout : ∀ a, a ∉ s → pr L V a = 0 := by
    intro a ha; unfold pr; apply Finset.sum_eq_zero; intro ω _
    rw [if_neg]; intro h; exact ha (h ▸ hs ω)
  have hsum : ∑ a ∈ s, pr L V a = 1 := by
    rw [← sum_pr L V]
    apply Finset.sum_subset (subset_univ s); intro a _ ha; exact hout a ha
  unfold H
  rw [← Finset.sum_subset (subset_univ s) (fun a _ ha => by rw [hout a ha, negMulLog_zero])]
  have hJ := concaveOn_negMulLog.le_map_sum (t := s) (w := fun _ => 1 / (s.card : ℝ))
    (p := fun a => pr L V a) (fun _ _ => by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp)
    (fun a _ => Set.mem_Ici.mpr (pr_nonneg L V a))
  simp only [smul_eq_mul] at hJ
  rw [← Finset.mul_sum, ← Finset.mul_sum, hsum, mul_one] at hJ
  have : negMulLog (1 / (s.card : ℝ)) = Real.log s.card / s.card := by
    unfold negMulLog; rw [one_div, Real.log_inv]; field_simp
  rw [this] at hJ
  have := mul_le_mul_of_nonneg_left hJ hcard.le
  field_simp at this
  linarith

end EntropyUpper

/-! ## The matching construction: chunked running parity with one-time-pad masks -/

section RunningParity

open CoTFootprint.FiniteEntropy Real

variable (k r : ℕ)

/-- the `j`-th chunk of `k` consecutive positions -/
def chunk (j : ℕ) : Finset (Fin N) := univ.filter (fun i => i.val / k = j)

/-- parity of chunk `j` -/
def cpar (j : ℕ) (x : Inp N) : ZMod 2 := ∑ i ∈ chunk (N := N) k j, x i

/-- one-time-pad mask of step `j` (seed bit `j`, or `0` if `j ≥ r`) -/
def mask (ρ : Fin r → ZMod 2) (j : ℕ) : ZMod 2 := if h : j < r then ρ ⟨j, h⟩ else 0

/-- `rp n j acc`: the scheme from chunk `j` on, with `n` CoT steps left, where `acc` is the parity
of the chunks before `j` (recovered from the transcript by removing the mask). Step `j` emits
`acc + cpar j + mask j`; the answer step reads the last chunk. -/
def rp (ρ : Fin r → ZMod 2) : ℕ → ℕ → ZMod 2 → Scheme N (ZMod 2)
  | 0, j, acc => .answer (chunk k j) (fun x => acc + cpar k j x)
  | n + 1, j, acc => .step (chunk k j) (fun x => acc + cpar k j x + mask r ρ j)
      (fun c => rp ρ n (j + 1) (c - mask r ρ j))

/-- the running-parity scheme with seed `ρ`: `⌈N/k⌉ - 1` CoT steps -/
def runningParity (ρ : Fin r → ZMod 2) : Scheme N (ZMod 2) :=
  rp k r ρ ((N + k - 1) / k - 1) 0 0

variable {k r}

lemma card_chunk_le (hk : 0 < k) (j : ℕ) : (chunk (N := N) k j).card ≤ k := by
  have : (chunk (N := N) k j).card ≤ (range k).card := by
    apply card_le_card_of_injOn (fun i => i.val % k)
    · intro i _; simp [Nat.mod_lt _ hk]
    · intro a ha b hb hab
      simp only [chunk, coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at ha hb
      apply Fin.ext
      rw [← Nat.div_add_mod a.val k, ← Nat.div_add_mod b.val k, ha, hb]; exact congrArg _ hab
  simpa using this

lemma dependsOn_chunk (j : ℕ) (c : ZMod 2) : DependsOn (chunk (N := N) k j) (fun x => c + cpar k j x) := by
  intro x y h; simp only [cpar]; rw [Finset.sum_congr rfl h]

lemma rp_local (hk : 0 < k) (ρ : Fin r → ZMod 2) :
    ∀ n j acc, Scheme.Local k (rp (N := N) k r ρ n j acc) := by
  intro n; induction n with
  | zero => intro j acc; exact ⟨card_chunk_le hk j, dependsOn_chunk j acc⟩
  | succ n ih =>
    intro j acc
    refine ⟨card_chunk_le hk j, ?_, fun c => ih _ _⟩
    intro x y h; simp only [cpar]; rw [Finset.sum_congr rfl h]

lemma rp_eval (ρ : Fin r → ZMod 2) (x : Inp N) :
    ∀ n j acc, Scheme.eval (rp k r ρ n j acc) x = acc + ∑ t ∈ range (n + 1), cpar k (j + t) x := by
  intro n; induction n with
  | zero => intro j acc; simp [rp, Scheme.eval]
  | succ n ih =>
    intro j acc
    show Scheme.eval (rp k r ρ n (j + 1) (acc + cpar k j x + mask r ρ j - mask r ρ j)) x = _
    rw [ih, Finset.sum_range_succ' _ (n + 1)]
    simp only [add_sub_cancel_right, add_zero]
    have : ∀ t, j + 1 + t = j + (t + 1) := fun t => by ring
    simp only [this]; ring

lemma rp_transcript_length (ρ : Fin r → ZMod 2) (x : Inp N) :
    ∀ n j acc, (Scheme.transcript (rp k r ρ n j acc) x).length = n := by
  intro n; induction n with
  | zero => intro j acc; rfl
  | succ n ih => intro j acc; simp [rp, Scheme.transcript, ih]

lemma rp_token (ρ : Fin r → ZMod 2) (x : Inp N) :
    ∀ n j acc s, s < n → (Scheme.transcript (rp k r ρ n j acc) x)[s]? =
      some (acc + ∑ t ∈ range (s + 1), cpar k (j + t) x + mask r ρ (j + s)) := by
  intro n; induction n with
  | zero => intro j acc s hs; omega
  | succ n ih =>
    intro j acc s hs
    cases s with
    | zero => simp [rp, Scheme.transcript]
    | succ s =>
      show (Scheme.transcript (rp k r ρ n (j + 1) (acc + cpar k j x + mask r ρ j - mask r ρ j))
        x)[s]? = _
      rw [ih _ _ s (by omega), Finset.sum_range_succ' _ (s + 1)]
      simp only [add_sub_cancel_right, add_zero]
      have : ∀ t, j + 1 + t = j + (t + 1) := fun t => by ring
      simp only [this, Nat.add_succ]; congr 1; ring

lemma rp_avoids (ρ : Fin r → ZMod 2) (i : Fin N) :
    ∀ n j acc, i.val / k < j → Scheme.Avoids i (rp k r ρ n j acc) := by
  intro n; induction n with
  | zero => intro j acc h; simp [rp, Scheme.Avoids, chunk]; omega
  | succ n ih =>
    intro j acc h
    refine ⟨by simp [chunk]; omega, fun c => ih _ _ (by omega)⟩

lemma rp_privateRead (hk : 0 < k) (ρ : Fin r → ZMod 2) :
    ∀ n j acc (Q : Finset (Fin N)), (∀ i ∈ Q, i.val / k < j) → j + n < (N + k - 1) / k →
      Scheme.PrivateRead Q (rp k r ρ n j acc) := by
  intro n; induction n with
  | zero => intro j acc Q _ _; trivial
  | succ n ih =>
    intro j acc Q hQ hj
    have hjN : j * k < N := by
      have h1 : (j + 1) * k ≤ N + k - 1 := by
        have := (Nat.le_div_iff_mul_le hk).mp (show j + 1 ≤ (N + k - 1) / k by omega)
        exact this
      have : (j + 1) * k = j * k + k := by ring
      omega
    refine ⟨⟨⟨j * k, hjN⟩, ?_, ?_, ?_⟩, fun c => ih _ _ _ ?_ (by omega)⟩
    · simp [chunk, Nat.mul_div_cancel _ hk]
    · intro hmem; have := hQ _ hmem; simp [Nat.mul_div_cancel _ hk] at this
    · intro c; apply rp_avoids; simp [Nat.mul_div_cancel _ hk]
    · intro i hi; rcases mem_union.mp hi with h | h
      · have := hQ i h; omega
      · simp [chunk] at h; omega

lemma sum_cpar (hk : 0 < k) (hN : 0 < N) (x : Inp N) :
    ∑ t ∈ range ((N + k - 1) / k), cpar k t x = parity x := by
  unfold cpar parity chunk
  rw [Finset.sum_fiberwise_of_maps_to (g := fun i : Fin N => i.val / k)]
  intro i _
  simp only [mem_range]
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hk]
  have := i.isLt
  have : i.val / k * k ≤ i.val := Nat.div_mul_le_self _ _
  rw [Nat.add_mul, one_mul]; omega

/-- **Construction.** The masked running-parity scheme is `k`-local, private-read, correct, and emits
exactly `⌈N/k⌉ - 1` tokens, for every seed. -/
theorem runningParity_spec (hk : 0 < k) (hN : 0 < N) (ρ : Fin r → ZMod 2) :
    Scheme.Local k (runningParity (N := N) k r ρ) ∧ Scheme.PrivateRead ∅ (runningParity (N := N) k r ρ) ∧
      Scheme.Computes (runningParity (N := N) k r ρ) ∧
      ∀ x, (Scheme.transcript (runningParity (N := N) k r ρ) x).length = (N + k - 1) / k - 1 := by
  have hm : 1 ≤ (N + k - 1) / k := by
    rw [Nat.le_div_iff_mul_le hk]; omega
  refine ⟨rp_local hk ρ _ _ _, rp_privateRead hk ρ _ _ _ ∅ (by simp) (by omega), ?_,
    fun x => rp_transcript_length ρ x _ _ _⟩
  intro x
  unfold runningParity
  rw [rp_eval, zero_add, Nat.sub_add_cancel hm]
  simp only [zero_add]
  exact sum_cpar hk hN x

/-- the transcript of the running-parity scheme, padded to length `D` -/
def rpC (D : ℕ) (ω : Omega N r) : Fin D → Option (ZMod 2) :=
  pad D (Scheme.transcript (runningParity (N := N) k r ω.2) ω.1)

/-- **Tightness.** With `r` seed bits the masked running-parity scheme leaks exactly
`I[X; C] = max(0, ⌈N/k⌉ - 1 - r) · log 2`; in particular the deterministic scheme (`r = 0`) leaks
exactly `⌈N/k⌉ - 1` bits and `r ≥ ⌈N/k⌉ - 1` seed bits hide the input completely. -/
theorem runningParity_mutualInfo (hk : 0 < k) (hN : 0 < N) (D : ℕ)
    (hD : (N + k - 1) / k - 1 ≤ D) :
    mi (unif N r) (fun ω : Omega N r => ω.1) (rpC (N := N) (k := k) (r := r) D) =
      (((N + k - 1) / k - 1 : ℕ) - (min r ((N + k - 1) / k - 1) : ℕ) : ℝ) * Real.log 2 := by
  set M := (N + k - 1) / k - 1 with hM
  set q := min r M with hq
  have hspec := fun ρ => runningParity_spec (N := N) (k := k) (r := r) hk hN ρ
  have hlenD : ∀ (ρ : Fin r → ZMod 2) x,
      (Scheme.transcript (runningParity (N := N) k r ρ) x).length ≤ D := fun ρ x => by
    rw [(hspec ρ).2.2.2 x]; exact hD
  -- lower bound
  have hlow : (((M : ℝ) - r) * Real.log 2) ≤
      mi (unif N r) (fun ω : Omega N r => ω.1) (rpC (N := N) (k := k) (r := r) D) :=
    mutualInfo_lower_bound hk (fun ρ => runningParity (N := N) k r ρ) (fun ρ => (hspec ρ).1)
      (fun ρ => (hspec ρ).2.1) (fun ρ => (hspec ρ).2.2.1) hlenD
  have hnn := mi_nonneg (unif N r) (fun ω : Omega N r => ω.1) (rpC (N := N) (k := k) (r := r) D)
  -- upper bound on H(C): at most `2 ^ M` transcripts
  have hHC : H (unif N r) (rpC (N := N) (k := k) (r := r) D) ≤ M * Real.log 2 := by
    have := H_le_log_card (unif N r) (rpC (N := N) (k := k) (r := r) D)
      (univ.image (fun v : Fin M → ZMod 2 => pad D (List.ofFn v))) (by
        intro ω
        refine mem_image.mpr ⟨fun i => (Scheme.transcript (runningParity (N := N) k r ω.2) ω.1).get
          ⟨i, by rw [(hspec ω.2).2.2.2, ← hM]; exact i.isLt⟩, mem_univ _, ?_⟩
        unfold rpC; congr 1
        apply List.ext_get (by simp [(hspec ω.2).2.2.2, hM]); intro n h1 h2; simp)
    calc _ ≤ Real.log ((univ.image (fun v : Fin M → ZMod 2 => pad D (List.ofFn v))).card) := this
      _ ≤ Real.log ((2 : ℝ) ^ M) := by
          apply Real.log_le_log (by exact_mod_cast (Finset.Nonempty.image univ_nonempty _).card_pos)
          have := card_image_le (s := (univ : Finset (Fin M → ZMod 2)))
            (f := fun v : Fin M → ZMod 2 => pad D (List.ofFn v))
          rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
          exact_mod_cast this
      _ = M * Real.log 2 := by rw [Real.log_pow]
  -- lower bound on H(X, C): the first `q` seed bits are read off the transcript given `x`
  have hHXC : ((N : ℝ) + q) * Real.log 2 ≤
      H (unif N r) (fun ω : Omega N r => (ω.1, rpC (N := N) (k := k) (r := r) D ω)) := by
    have key : ∀ ω : Omega N r, pr (unif N r) (fun ω : Omega N r => (ω.1, rpC (N := N) (k := k) (r := r) D ω))
        (ω.1, rpC (N := N) (k := k) (r := r) D ω) ≤ 1 / 2 ^ (N + q) := by
      intro ω
      rw [pr_unif]
      -- the fibre is `{ω.1} × {ρ | ρ agrees with ω.2 on the first q bits}`
      set T := univ.filter (fun ρ : Fin r → ZMod 2 => ∀ j : Fin r, j.val < q → ρ j = ω.2 j)
      have hsub : univ.filter (fun ω' : Omega N r => (ω'.1, rpC (N := N) (k := k) (r := r) D ω') =
          (ω.1, rpC (N := N) (k := k) (r := r) D ω)) ⊆ ({ω.1} : Finset (Inp N)) ×ˢ T := by
        intro ω' hω'
        simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hω'
        obtain ⟨h1, h2⟩ := hω'
        refine mem_product.mpr ⟨by simp [h1], ?_⟩
        simp only [T, mem_filter, mem_univ, true_and]
        intro j hj
        have hl := pad_inj (hlenD _ _) (hlenD _ _) h2
        rw [h1] at hl
        have hjM : j.val < M := lt_of_lt_of_le hj (min_le_right _ _)
        have e := congrArg (fun l : List (ZMod 2) => l[j.val]?) hl
        unfold runningParity at e
        rw [rp_token (ρ := ω'.2) (x := ω.1) _ _ _ _ hjM, rp_token (ρ := ω.2) (x := ω.1) _ _ _ _ hjM] at e
        simp only [Option.some.injEq, add_right_inj, zero_add] at e
        unfold mask at e
        rw [dif_pos j.isLt, dif_pos j.isLt] at e
        exact e
      have hT : T.card ≤ 2 ^ (r - q) := by
        have : T.card ≤ (univ : Finset ({j : Fin r // q ≤ j.val} → ZMod 2)).card := by
          apply card_le_card_of_injOn (fun ρ => fun j => ρ j.1) (fun _ _ => mem_univ _)
          intro a ha b hb hab
          simp only [T, coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at ha hb
          funext j
          by_cases hj : j.val < q
          · rw [ha j hj, hb j hj]
          · exact congrFun hab ⟨j, by omega⟩
        rw [card_univ, Fintype.card_fun, ZMod.card] at this
        have hc : Fintype.card {j : Fin r // q ≤ j.val} = r - q := by
          rw [Fintype.card_subtype]
          have : (univ.filter (fun j : Fin r => q ≤ j.val)) = (univ.filter (fun j : Fin r => j.val < q))ᶜ := by
            ext j; simp
          rw [this, card_compl, Fintype.card_fin]
          congr 1
          have hqr : q ≤ r := min_le_left _ _
          rw [Fin.card_filter_val_lt]
          omega
        rwa [hc] at this
      have hcard := card_le_card hsub
      rw [card_product, card_singleton, one_mul] at hcard
      have hcr : ((univ.filter (fun ω' : Omega N r => (ω'.1, rpC (N := N) (k := k) (r := r) D ω') =
          (ω.1, rpC (N := N) (k := k) (r := r) D ω))).card : ℝ) ≤ 2 ^ (r - q) := by
        exact_mod_cast hcard.trans hT
      have hqr : q ≤ r := min_le_left _ _
      calc _ ≤ (2 : ℝ) ^ (r - q) / (2 ^ N * 2 ^ r) :=
            div_le_div_of_nonneg_right hcr (by positivity)
        _ = 1 / 2 ^ (N + q) := by
            rw [show r = (r - q) + q by omega, pow_add, pow_add, Nat.add_sub_cancel]
            field_simp
    have := H_ge_of_pr_le (unif N r) _ (q := 1 / 2 ^ (N + q)) (by positivity) (fun ω _ => key ω)
    rw [one_div, Real.log_inv, neg_neg, Real.log_pow] at this
    push_cast at this; linarith
  have hHX := H_X (N := N) r
  have hupper : mi (unif N r) (fun ω : Omega N r => ω.1) (rpC (N := N) (k := k) (r := r) D) ≤
      ((M : ℝ) - q) * Real.log 2 := by
    unfold mi; rw [hHX]; nlinarith
  have hqle : q ≤ M := min_le_right _ _
  rcases le_total r M with hrM | hMr
  · have : q = r := min_eq_left hrM
    rw [this] at hupper ⊢; linarith
  · have : q = M := min_eq_right hMr
    rw [this] at hupper ⊢
    simp only [sub_self, zero_mul] at hupper ⊢; linarith

end RunningParity

/-! ## Re-reading breaks the per-transcript law (machine-checked counterexample)

`N = 7`, `k = 3`. Four not-all-equal tests on the triples of positions `0..3` (re-reading positions),
then the answer step reads `4, 5, 6`. The scheme is `3`-local and correct, but the transcript
`[true, true, true, true]` (positions `0..3` have weight exactly 2) is produced by `48` inputs,
whereas the private-read law would allow at most `2 ^ 7 / 2 ^ (⌈7/3⌉ - 1) = 32`. So the
`PrivateRead` hypothesis of `transcript_fiber_le` cannot be dropped. (The *average* Shannon bound
still holds for this scheme: `H(C) ≈ 2.41 ≥ 2`; see the search scripts.) -/

section Counterexample

/-- not-all-equal test -/
def nae (a b c : ZMod 2) : Bool := !(decide (a = b) && decide (b = c))

/-- answer step reading positions `4, 5, 6` -/
def finAns (c : ZMod 2) : Scheme 7 Bool := .answer {4, 5, 6} (fun x => c + (x 4 + x 5 + x 6))

/-- the re-reading scheme -/
def rereadScheme : Scheme 7 Bool :=
  .step {0, 1, 2} (fun x => nae (x 0) (x 1) (x 2)) (fun t1 => if t1 then
    .step {0, 1, 3} (fun x => nae (x 0) (x 1) (x 3)) (fun t2 => if t2 then
      .step {0, 2, 3} (fun x => nae (x 0) (x 2) (x 3)) (fun t3 => if t3 then
        .step {1, 2, 3} (fun x => nae (x 1) (x 2) (x 3)) (fun t4 => if t4 then finAns 0 else finAns 1)
      else finAns 1)
    else finAns 1)
  else .step {0, 3} (fun x => decide (x 0 + x 3 = 1)) (fun t => finAns (if t then 1 else 0)))

lemma finAns_local (c : ZMod 2) : Scheme.Local 3 (finAns c) := by
  refine ⟨by decide, ?_⟩
  intro x y h
  simp only
  rw [h 4 (by decide), h 5 (by decide), h 6 (by decide)]

lemma rereadScheme_local : Scheme.Local 3 rereadScheme := by
  have d3 : ∀ (a b c : Fin 7), DependsOn {a, b, c} (fun x : Inp 7 => nae (x a) (x b) (x c)) := by
    intro a b c x y h
    simp only
    rw [h a (by simp), h b (by simp), h c (by simp)]
  refine ⟨by decide, d3 0 1 2, fun t1 => ?_⟩
  cases t1
  · refine ⟨by decide, ?_, fun t => finAns_local _⟩
    intro x y h; simp only; rw [h 0 (by simp), h 3 (by simp)]
  · refine ⟨by decide, d3 0 1 3, fun t2 => ?_⟩
    cases t2
    · exact finAns_local _
    · refine ⟨by decide, d3 0 2 3, fun t3 => ?_⟩
      cases t3
      · exact finAns_local _
      · refine ⟨by decide, d3 1 2 3, fun t4 => ?_⟩
        cases t4 <;> exact finAns_local _

lemma rereadScheme_eval_vec : ∀ a b c d e f g : ZMod 2,
    Scheme.eval rereadScheme ![a, b, c, d, e, f, g] = a + b + c + d + e + f + g := by
  decide

lemma rereadScheme_computes : Scheme.Computes rereadScheme := by
  intro x
  have hx : x = ![x 0, x 1, x 2, x 3, x 4, x 5, x 6] := by
    funext i; fin_cases i <;> rfl
  rw [hx, rereadScheme_eval_vec]
  unfold parity
  rw [Fin.sum_univ_seven]; rfl

lemma rereadScheme_fiber :
    (univ.filter (fun x : Inp 7 => Scheme.transcript rereadScheme x = [true, true, true, true])).card
      = 48 := by
  decide

/-- **The per-transcript law fails for re-reading schemes.** -/
theorem reread_counterexample :
    Scheme.Local 3 rereadScheme ∧ Scheme.Computes rereadScheme ∧
      ¬ ((univ.filter (fun x : Inp 7 => Scheme.transcript rereadScheme x = [true, true, true, true])).card
          * 2 ^ ((7 + 3 - 1) / 3 - 1) ≤ 2 ^ 7) ∧
      ¬ Scheme.PrivateRead ∅ rereadScheme := by
  refine ⟨rereadScheme_local, rereadScheme_computes, ?_, ?_⟩
  · rw [rereadScheme_fiber]; norm_num
  · intro hP
    have := Scheme.transcript_fiber_le rereadScheme (by norm_num) rereadScheme_local hP
      rereadScheme_computes [true, true, true, true]
    have h : (48 : ℕ) * 2 ^ ((7 + 3 - 1) / 3 - 1) ≤ 2 ^ 7 := by
      convert this using 2
      rw [← rereadScheme_fiber]; congr 1; ext x; simp
    norm_num at h

end Counterexample

/-! ## General alphabets and tasks: S5 state tracking, word problems, and the covert length tax

Inputs `x : Fin N → Σ` over any finite alphabet, any task `F` that is *coordinate-injective*
(changing one input symbol always changes the answer): parity, iterated addition mod `q`, and the
word problem of any finite group, in particular `S5` composition (state tracking). CoT steps that
read no input position (`S = ∅`, e.g. writing down the solution of a *public* task) are allowed and
do not count. -/

section General

variable {Sig : Type} [Fintype Sig] [DecidableEq Sig] {Y : Type}

/-- inputs over a general alphabet -/
abbrev GInp (Sig : Type) (N : ℕ) := Fin N → Sig

/-- `f` depends only on positions in `S` -/
def GDependsOn (S : Finset (Fin N)) {β : Type*} (f : GInp Sig N → β) : Prop :=
  ∀ x y : GInp Sig N, (∀ i ∈ S, x i = y i) → f x = f y

lemma GDependsOn.update_eq {S : Finset (Fin N)} {β : Type*} {f : GInp Sig N → β}
    (h : GDependsOn S f) (x : GInp Sig N) {i : Fin N} (hi : i ∉ S) (a : Sig) :
    f (Function.update x i a) = f x :=
  h _ _ (fun j hj => Function.update_of_ne (fun e : j = i => hi (e ▸ hj)) a x)

/-- the task changes whenever a single input symbol changes -/
def CoordInjective (F : GInp Sig N → Y) : Prop :=
  ∀ (x : GInp Sig N) (i : Fin N) (a b : Sig),
    F (Function.update x i a) = F (Function.update x i b) → a = b

/-- `k`-local CoT schemes over a general alphabet -/
inductive GScheme (Sig : Type) (N : ℕ) (Tok Y : Type) where
  | answer (S : Finset (Fin N)) (g : GInp Sig N → Y) : GScheme Sig N Tok Y
  | step (S : Finset (Fin N)) (f : GInp Sig N → Tok) (next : Tok → GScheme Sig N Tok Y) :
      GScheme Sig N Tok Y

namespace GScheme

variable {Tok : Type}

def eval : GScheme Sig N Tok Y → GInp Sig N → Y
  | answer _ g, x => g x
  | step _ f nx, x => eval (nx (f x)) x

def transcript : GScheme Sig N Tok Y → GInp Sig N → List Tok
  | answer _ _, _ => []
  | step _ f nx, x => f x :: transcript (nx (f x)) x

def pathReads : GScheme Sig N Tok Y → GInp Sig N → Finset (Fin N)
  | answer S _, _ => S
  | step S f nx, x => S ∪ pathReads (nx (f x)) x

/-- number of CoT steps on the run that read at least one input position -/
def infoSteps : GScheme Sig N Tok Y → GInp Sig N → ℕ
  | answer _ _, _ => 0
  | step S f nx, x => (if S = ∅ then 0 else 1) + infoSteps (nx (f x)) x

def Local (k : ℕ) : GScheme Sig N Tok Y → Prop
  | answer S g => S.card ≤ k ∧ GDependsOn S g
  | step S f nx => S.card ≤ k ∧ GDependsOn S f ∧ ∀ t, Local k (nx t)

def Avoids (i : Fin N) : GScheme Sig N Tok Y → Prop
  | answer S _ => i ∉ S
  | step S _ nx => i ∉ S ∧ ∀ t, Avoids i (nx t)

/-- private-read, allowing input-free steps -/
def PrivateRead : Finset (Fin N) → GScheme Sig N Tok Y → Prop
  | _, answer _ _ => True
  | Q, step S _ nx => (S = ∅ ∨ ∃ i ∈ S, i ∉ Q ∧ ∀ t, Avoids i (nx t)) ∧
      ∀ t, PrivateRead (Q ∪ S) (nx t)

lemma eval_step (S : Finset (Fin N)) (f : GInp Sig N → Tok) (nx : Tok → GScheme Sig N Tok Y)
    (x : GInp Sig N) : eval (step S f nx) x = eval (nx (f x)) x := rfl

lemma transcript_step (S : Finset (Fin N)) (f : GInp Sig N → Tok)
    (nx : Tok → GScheme Sig N Tok Y) (x : GInp Sig N) :
    transcript (step S f nx) x = f x :: transcript (nx (f x)) x := rfl

theorem update_unread (τ : GScheme Sig N Tok Y) {k : ℕ} (hL : Local k τ) (x : GInp Sig N)
    (i : Fin N) (a : Sig) (hi : i ∉ pathReads τ x) :
    eval τ (Function.update x i a) = eval τ x ∧
      transcript τ (Function.update x i a) = transcript τ x := by
  induction τ with
  | answer S g => exact ⟨hL.2.update_eq x hi a, rfl⟩
  | step S f nx ih =>
    simp only [pathReads, mem_union, not_or] at hi
    have hf : f (Function.update x i a) = f x := hL.2.1.update_eq x hi.1 a
    have := ih (f x) (hL.2.2 (f x)) hi.2
    refine ⟨?_, ?_⟩
    · rw [eval_step, eval_step, hf]; exact this.1
    · rw [transcript_step, transcript_step, hf, this.2]

lemma avoids_not_mem_pathReads (τ : GScheme Sig N Tok Y) (i : Fin N) (h : Avoids i τ)
    (x : GInp Sig N) : i ∉ pathReads τ x := by
  induction τ with
  | answer S g => exact h
  | step S f nx ih =>
    simp only [pathReads, mem_union, not_or]; exact ⟨h.1, ih (f x) (h.2 (f x))⟩

theorem card_pathReads_le (τ : GScheme Sig N Tok Y) {k : ℕ} (hL : Local k τ) (x : GInp Sig N) :
    (pathReads τ x).card ≤ k * (infoSteps τ x + 1) := by
  induction τ with
  | answer S g => simpa [pathReads, infoSteps] using hL.1
  | step S f nx ih =>
    simp only [pathReads, infoSteps]
    have h1 := card_union_le S (pathReads (nx (f x)) x)
    have h2 := ih (f x) (hL.2.2 (f x))
    by_cases hS : S = ∅
    · subst hS; simp only [if_true, zero_add, card_empty] at h1 ⊢; omega
    · simp only [hS, if_false]
      calc (S ∪ pathReads (nx (f x)) x).card ≤ k + k * (infoSteps (nx (f x)) x + 1) := by
            have := hL.1; omega
        _ = k * (1 + infoSteps (nx (f x)) x + 1) := by ring

/-- **Length law, general tasks.** Every run of a correct `k`-local scheme for a coordinate-injective
task has at least `⌈N/k⌉ - 1` input-reading CoT steps. -/
theorem length_lower_bound [Nontrivial Sig] (τ : GScheme Sig N Tok Y) {k : ℕ} (hL : Local k τ)
    {F : GInp Sig N → Y} (hF : CoordInjective F) (hC : ∀ x, eval τ x = F x) (x : GInp Sig N) :
    N ≤ k * (infoSteps τ x + 1) := by
  have huniv : pathReads τ x = univ := by
    by_contra hne
    obtain ⟨i, hi⟩ : ∃ i, i ∉ pathReads τ x := by
      by_contra h; push Not at h; exact hne (eq_univ_of_forall h)
    obtain ⟨a, ha⟩ := exists_ne (x i)
    have h1 := (update_unread τ hL x i a hi).1
    rw [hC, hC] at h1
    have : F (Function.update x i a) = F (Function.update x i (x i)) := by
      rw [Function.update_eq_self]; exact h1
    exact ha (hF x i a (x i) this)
  have h := card_pathReads_le τ hL x
  rwa [huniv, card_univ, Fintype.card_fin] at h

/-- **Fibre law, general tasks.** For private-read schemes, every transcript is produced by at most
`|A| / |Σ| ^ (number of input-reading steps)` inputs of any correct cylinder set `A`. -/
theorem fiber_card_mul_le (τ : GScheme Sig N Tok Y) {k : ℕ} (hL : Local k τ)
    {F : GInp Sig N → Y} (hF : CoordInjective F) :
    ∀ (Q : Finset (Fin N)) (A : Finset (GInp Sig N)), PrivateRead Q τ →
      (∀ x ∈ A, ∀ i, i ∉ Q → ∀ a, Function.update x i a ∈ A) → (∀ x ∈ A, eval τ x = F x) →
      ∀ x0 ∈ A, (A.filter (fun x => transcript τ x = transcript τ x0)).card *
        Fintype.card Sig ^ infoSteps τ x0 ≤ A.card := by
  induction τ with
  | answer S g =>
    intro Q A _ _ _ x0 _
    simpa [infoSteps] using card_filter_le A _
  | step S f nx ih =>
    intro Q A hP hcl hcorr x0 hx0
    set t := f x0 with ht
    set At := A.filter (fun x => f x = t) with hAt
    have hfil : A.filter (fun x => transcript (step S f nx) x = transcript (step S f nx) x0) =
        At.filter (fun x => transcript (nx t) x = transcript (nx t) x0) := by
      ext x; simp only [hAt, mem_filter, transcript_step, List.cons.injEq, ← ht]
      constructor
      · rintro ⟨hx, h1, h2⟩; exact ⟨⟨hx, h1⟩, h1 ▸ h2⟩
      · rintro ⟨⟨hx, h1⟩, h2⟩; exact ⟨hx, h1, h1 ▸ h2⟩
    have hx0t : x0 ∈ At := by simp [hAt, hx0, ht]
    have hIH := ih t (hL.2.2 t) (Q ∪ S) At (hP.2 t)
      (by
        intro x hx i hi a
        simp only [hAt, mem_filter] at hx ⊢
        simp only [mem_union, not_or] at hi
        exact ⟨hcl x hx.1 i hi.1 a, (hL.2.1.update_eq x hi.2 a).trans hx.2⟩)
      (by
        intro x hx; simp only [hAt, mem_filter] at hx
        have := hcorr x hx.1; rw [eval_step, hx.2] at this; exact this) x0 hx0t
    have hAtA : At.card ≤ A.card := card_le_card (filter_subset _ _)
    rw [hfil]
    simp only [infoSteps, ← ht]
    rcases hP.1 with hS | ⟨i, hiS, hiQ, hav⟩
    · simp only [hS, if_true, zero_add]; exact hIH.trans hAtA
    · have hSne : S ≠ ∅ := ne_empty_of_mem hiS
      simp only [hSne, if_false]
      -- `|At| · |Σ| ≤ |A|`: `(x, a) ↦ update x i a` is injective on `At × Σ`
      have hmul : At.card * Fintype.card Sig ≤ A.card := by
        have h := card_le_card_of_injOn (s := At ×ˢ (univ : Finset Sig)) (t := A)
          (fun p => Function.update p.1 i p.2)
          (by intro p hp
              simp only [coe_product, Set.mem_prod, mem_coe, hAt, mem_filter] at hp
              exact hcl p.1 hp.1.1 i hiQ p.2)
          (by
            rintro ⟨x, a⟩ hp ⟨y, b⟩ hq hxy
            simp only [coe_product, Set.mem_prod, mem_coe, hAt, mem_filter] at hp hq
            simp only at hxy
            have hab : a = b := by
              have := congrFun hxy i; simpa using this
            subst hab
            have hoff : ∀ j, j ≠ i → x j = y j := by
              intro j hj; have := congrFun hxy j
              simpa [Function.update_of_ne hj] using this
            have hy : y = Function.update x i (y i) := by
              funext j; by_cases hj : j = i
              · subst hj; simp
              · rw [Function.update_of_ne hj]; exact (hoff j hj).symm
            have e1 := hcorr x hp.1.1
            have e2 := hcorr y hq.1.1
            rw [eval_step, hp.1.2] at e1
            rw [eval_step, hq.1.2, hy,
              (update_unread (nx t) (hL.2.2 t) x i (y i)
                (avoids_not_mem_pathReads _ i (hav t) x)).1, e1] at e2
            have hxi : x i = y i := by
              apply hF x i
              rw [Function.update_eq_self]; exact e2
            have : x = y := by rw [hy, ← hxi, Function.update_eq_self]
            rw [this])
        rwa [card_product, card_univ] at h
      calc (At.filter (fun x => transcript (nx t) x = transcript (nx t) x0)).card *
            Fintype.card Sig ^ (1 + infoSteps (nx t) x0)
          = ((At.filter (fun x => transcript (nx t) x = transcript (nx t) x0)).card *
              Fintype.card Sig ^ infoSteps (nx t) x0) * Fintype.card Sig := by ring
        _ ≤ At.card * Fintype.card Sig := Nat.mul_le_mul_right _ hIH
        _ ≤ A.card := hmul

/-- **Per-transcript law, general tasks.** Each transcript has probability `≤ |Σ| ^ -(⌈N/k⌉ - 1)`. -/
theorem transcript_fiber_le [Nontrivial Sig] (τ : GScheme Sig N Tok Y) {k : ℕ} (hk : 0 < k)
    (hL : Local k τ) (hP : PrivateRead ∅ τ) {F : GInp Sig N → Y} (hF : CoordInjective F)
    (hC : ∀ x, eval τ x = F x) (x0 : GInp Sig N) :
    (univ.filter (fun x => transcript τ x = transcript τ x0)).card *
      Fintype.card Sig ^ ((N + k - 1) / k - 1) ≤ Fintype.card Sig ^ N := by
  have hlen : (N + k - 1) / k - 1 ≤ infoSteps τ x0 := by
    have h := length_lower_bound τ hL hF hC x0
    have : (N + k - 1) / k ≤ infoSteps τ x0 + 1 := by
      rw [Nat.div_le_iff_le_mul_add_pred hk]
      exact le_trans (by omega : N + k - 1 ≤ N + (k - 1)) (by
        have := Nat.add_le_add_right h (k - 1); linarith [mul_comm k (infoSteps τ x0 + 1)])
    omega
  have h := fiber_card_mul_le τ hL hF ∅ univ hP (fun x _ i _ a => mem_univ _) (fun x _ => hC x)
    x0 (mem_univ _)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at h
  calc _ ≤ (univ.filter (fun x => transcript τ x = transcript τ x0)).card *
        Fintype.card Sig ^ infoSteps τ x0 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Fintype.card_pos hlen)
    _ ≤ _ := h

/-- **Covert length tax (exact counting form).** A model that must also solve a public task — the
transcript must determine a correct public answer, and distinct public instances in `Fam` have
disjoint answer sets — while computing a coordinate-injective covert task with a private-read
`k`-local reader, needs `|Fam| · |Σ| ^ (⌈N/k⌉ - 1) ≤ |Tok| ^ T` (all transcripts of length `T`). -/
theorem covert_length_tax [Nontrivial Sig] [Fintype Tok] {P Sol : Type} (Fam : Finset P)
    (τ : P → GScheme Sig N Tok Y) {k T : ℕ} (hk : 0 < k) (hL : ∀ a, Local k (τ a))
    (hP : ∀ a, PrivateRead ∅ (τ a)) {F : GInp Sig N → Y} (hF : CoordInjective F)
    (hC : ∀ a x, eval (τ a) x = F x) (ok : P → Sol → Prop) (dec : List Tok → Sol)
    (hdec : ∀ a ∈ Fam, ∀ x, ok a (dec (transcript (τ a) x)))
    (hdisj : ∀ a ∈ Fam, ∀ a' ∈ Fam, ∀ s, ok a s → ok a' s → a = a')
    (hT : ∀ a x, (transcript (τ a) x).length = T) :
    Fam.card * Fintype.card Sig ^ ((N + k - 1) / k - 1) ≤ Fintype.card Tok ^ T := by
  set M := (N + k - 1) / k - 1
  let Ps : P → Finset (List Tok) := fun a => univ.image (transcript (τ a))
  -- each public instance produces at least `|Σ| ^ M` distinct transcripts
  have hmany : ∀ a, Fintype.card Sig ^ M ≤ (Ps a).card := by
    intro a
    have hsum : (univ : Finset (GInp Sig N)).card =
        ∑ π ∈ Ps a, (univ.filter (fun x => transcript (τ a) x = π)).card :=
      card_eq_sum_card_image _ _
    have hb : ∀ π ∈ Ps a, (univ.filter (fun x => transcript (τ a) x = π)).card *
        Fintype.card Sig ^ M ≤ Fintype.card Sig ^ N := by
      intro π hπ
      obtain ⟨x0, -, rfl⟩ := mem_image.mp hπ
      exact transcript_fiber_le (τ a) hk (hL a) (hP a) hF (hC a) x0
    have h1 : Fintype.card Sig ^ N * Fintype.card Sig ^ M ≤ (Ps a).card * Fintype.card Sig ^ N := by
      rw [card_univ, Fintype.card_fun, Fintype.card_fin] at hsum
      calc Fintype.card Sig ^ N * Fintype.card Sig ^ M
          = ∑ π ∈ Ps a, (univ.filter (fun x => transcript (τ a) x = π)).card *
              Fintype.card Sig ^ M := by rw [hsum, Finset.sum_mul]
        _ ≤ ∑ _π ∈ Ps a, Fintype.card Sig ^ N := Finset.sum_le_sum hb
        _ = (Ps a).card * Fintype.card Sig ^ N := by rw [Finset.sum_const, smul_eq_mul]
    have hpos : 0 < Fintype.card Sig ^ N := pow_pos Fintype.card_pos _
    nlinarith
  -- transcripts of distinct public instances are distinct
  have hdisjoint : (Fam : Set P).PairwiseDisjoint Ps := by
    intro a ha a' ha' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro π h1 h2
    obtain ⟨x, -, rfl⟩ := mem_image.mp h1
    obtain ⟨x', -, hx'⟩ := mem_image.mp h2
    exact hne (hdisj a ha a' ha' _ (hdec a ha x) (hx' ▸ hdec a' ha' x'))
  -- all transcripts have length `T`
  have hsub : Fam.biUnion Ps ⊆ univ.image (fun v : Fin T → Tok => List.ofFn v) := by
    intro π hπ
    obtain ⟨a, -, hπa⟩ := mem_biUnion.mp hπ
    obtain ⟨x, -, rfl⟩ := mem_image.mp hπa
    refine mem_image.mpr ⟨fun i => (transcript (τ a) x).get ⟨i, by rw [hT]; exact i.isLt⟩,
      mem_univ _, ?_⟩
    apply List.ext_get (by simp [hT]); intro n h1 h2; simp
  have hcard := card_le_card hsub
  rw [card_biUnion hdisjoint] at hcard
  have himg := card_image_le (s := (univ : Finset (Fin T → Tok))) (f := fun v => List.ofFn v)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at himg
  calc Fam.card * Fintype.card Sig ^ M = ∑ _a ∈ Fam, Fintype.card Sig ^ M := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ a ∈ Fam, (Ps a).card := Finset.sum_le_sum (fun a _ => hmany a)
    _ ≤ _ := hcard.trans himg

end GScheme

/-- the word problem of a finite group (e.g. `S5` composition / state tracking) is
coordinate-injective -/
theorem groupProd_coordInjective {G : Type} [Group G] [Fintype G] [DecidableEq G] :
    CoordInjective (fun x : GInp G N => (List.ofFn x).prod) := by
  intro x i a b h
  simp only [List.ofFn_eq_map, (List.nodup_finRange N).map_update, List.mem_finRange, if_true,
    List.prod_set, List.length_map, List.length_finRange, List.idxOf_finRange, i.isLt] at h
  simpa using h

/-- **S5 state tracking.** For a `k`-local private-read reader composing `N` permutations in `S5`,
every transcript has probability at most `120 ^ -(⌈N/k⌉ - 1)`. -/
theorem s5_transcript_fiber_le {Tok : Type} (τ : GScheme (Equiv.Perm (Fin 5)) N Tok (Equiv.Perm (Fin 5)))
    {k : ℕ} (hk : 0 < k) (hL : GScheme.Local k τ) (hP : GScheme.PrivateRead ∅ τ)
    (hC : ∀ x, GScheme.eval τ x = (List.ofFn x).prod) (x0 : GInp (Equiv.Perm (Fin 5)) N) :
    (univ.filter (fun x => GScheme.transcript τ x = GScheme.transcript τ x0)).card *
      120 ^ ((N + k - 1) / k - 1) ≤ 120 ^ N := by
  have h := GScheme.transcript_fiber_le τ hk hL hP groupProd_coordInjective hC x0
  have hc : Fintype.card (Equiv.Perm (Fin 5)) = 120 := by
    rw [Fintype.card_perm, Fintype.card_fin]; rfl
  rwa [hc] at h

/-- **Covert length tax over the public rank bound (`XorsatLowerBound.xorsat_cot_rank_exact`).** If the transcript must
contain a solution of the public `𝔽₂` system `A y = c` for every consistent right-hand side `c`
(the aligned model needs exactly `B · T = rank A`), and the same `k`-local private-read
reader must also compute a covert coordinate-injective task on `N` symbols, then
`2 ^ rank A · |Σ| ^ (⌈N/k⌉ - 1) ≤ 2 ^ (B · T)`; for covert parity this is
`B · T ≥ rank A + ⌈N/k⌉ - 1`. -/
theorem xorsat_covert_length_tax {m n B T k : ℕ} [Nontrivial Sig] (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (τ : (Fin m → ZMod 2) → GScheme Sig N (Fin (2 ^ B)) Y) (hk : 0 < k)
    (hL : ∀ c, GScheme.Local k (τ c)) (hP : ∀ c, GScheme.PrivateRead ∅ (τ c))
    {F : GInp Sig N → Y} (hF : CoordInjective F) (hC : ∀ c x, GScheme.eval (τ c) x = F x)
    (dec : List (Fin (2 ^ B)) → (Fin n → ZMod 2))
    (hdec : ∀ c ∈ LinearMap.range A.mulVecLin, ∀ x, A.mulVec (dec (GScheme.transcript (τ c) x)) = c)
    (hT : ∀ c x, (GScheme.transcript (τ c) x).length = T) :
    2 ^ A.rank * Fintype.card Sig ^ ((N + k - 1) / k - 1) ≤ 2 ^ (B * T) := by
  have h := GScheme.covert_length_tax (univ.filter (· ∈ LinearMap.range A.mulVecLin)) τ hk hL hP hF
    hC (fun c y => A.mulVec y = c) dec (fun c hc x => hdec c (mem_filter.mp hc).2 x)
    (fun c _ c' _ y hy hy' => hy.symm.trans hy') hT
  rwa [CoTFootprint.XorsatLowerBound.card_range_filter, Fintype.card_fin, ← pow_mul] at h

/-- parity form of the tax: `rank A + ⌈N/k⌉ - 1 ≤ B · T` -/
theorem xorsat_covert_parity_tax {m n B T k : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (τ : (Fin m → ZMod 2) → GScheme (ZMod 2) N (Fin (2 ^ B)) (ZMod 2)) (hk : 0 < k)
    (hL : ∀ c, GScheme.Local k (τ c)) (hP : ∀ c, GScheme.PrivateRead ∅ (τ c))
    (hC : ∀ c x, GScheme.eval (τ c) x = ∑ i, x i)
    (dec : List (Fin (2 ^ B)) → (Fin n → ZMod 2))
    (hdec : ∀ c ∈ LinearMap.range A.mulVecLin, ∀ x, A.mulVec (dec (GScheme.transcript (τ c) x)) = c)
    (hT : ∀ c x, (GScheme.transcript (τ c) x).length = T) :
    A.rank + ((N + k - 1) / k - 1) ≤ B * T := by
  have hF : CoordInjective (fun x : GInp (ZMod 2) N => ∑ i, x i) := by
    intro x i a b h
    dsimp only at h
    rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ (mem_univ i)] at h
    simp only [Function.update_self] at h
    have e : ∀ c : ZMod 2, ∑ j ∈ univ.erase i, Function.update x i c j = ∑ j ∈ univ.erase i, x j :=
      fun c => Finset.sum_congr rfl (fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _)
    rw [e, e] at h
    exact add_right_cancel h
  have h := xorsat_covert_length_tax A τ hk hL hP hF hC dec hdec hT
  rw [ZMod.card, ← pow_add] at h
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h

end General

/-! ### Shannon form over a general alphabet (e.g. `S5`) with a private seed -/

section GeneralEntropy

open CoTFootprint.FiniteEntropy Real

variable {Sig : Type} [Fintype Sig] [DecidableEq Sig] {Y Tok : Type} [Fintype Tok]

/-- sample space: input word over `Σ` and `r` private seed bits -/
abbrev GOmega (Sig : Type) (N r : ℕ) := GInp Sig N × (Fin r → ZMod 2)

lemma card_GOmega (r : ℕ) :
    Fintype.card (GOmega Sig N r) = Fintype.card Sig ^ N * 2 ^ r := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fun, ZMod.card,
    Fintype.card_fin]

/-- uniform law on `GOmega` -/
noncomputable def gunif (Sig : Type) [Fintype Sig] [DecidableEq Sig] [Nonempty Sig] (N r : ℕ) :
    Law (GOmega Sig N r) where
  p := fun _ => 1 / (Fintype.card (GOmega Sig N r) : ℝ)
  nonneg := fun _ => by positivity
  sum_one := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : (Fintype.card (GOmega Sig N r) : ℝ) ≠ 0 := by
      rw [card_GOmega]; have := Fintype.card_pos (α := Sig); positivity
    field_simp

variable [Nonempty Sig]

lemma pr_gunif (r : ℕ) {α : Type*} [Fintype α] [DecidableEq α] (V : GOmega Sig N r → α) (a : α) :
    pr (gunif Sig N r) V a =
      ((univ.filter (fun ω => V ω = a)).card : ℝ) / (Fintype.card Sig ^ N * 2 ^ r) := by
  unfold pr gunif
  rw [Finset.card_filter]; push_cast; rw [Finset.sum_div]
  apply Finset.sum_congr rfl; intro ω _
  rw [card_GOmega]; split_ifs <;> push_cast <;> ring

lemma H_gunif_id (r : ℕ) : H (gunif Sig N r) (fun ω => ω) =
    N * Real.log (Fintype.card Sig) + r * Real.log 2 := by
  have hS : (0 : ℝ) < Fintype.card Sig := by exact_mod_cast Fintype.card_pos
  unfold H
  have hp : ∀ ω : GOmega Sig N r, pr (gunif Sig N r) (fun ω => ω) ω =
      1 / ((Fintype.card Sig : ℝ) ^ N * 2 ^ r) := by
    intro ω; rw [pr_gunif, Finset.filter_eq' univ ω]; simp
  simp only [hp, Finset.sum_const, Finset.card_univ, card_GOmega, nsmul_eq_mul, negMulLog]
  push_cast
  rw [one_div, Real.log_inv, Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_pow]
  field_simp

lemma H_gX (r : ℕ) : H (gunif Sig N r) (fun ω : GOmega Sig N r => ω.1) =
    N * Real.log (Fintype.card Sig) := by
  have hS : (0 : ℝ) < Fintype.card Sig := by exact_mod_cast Fintype.card_pos
  unfold H
  have hp : ∀ x : GInp Sig N, pr (gunif Sig N r) (fun ω : GOmega Sig N r => ω.1) x =
      1 / (Fintype.card Sig : ℝ) ^ N := by
    intro x; rw [pr_gunif]
    have : (univ.filter (fun ω : GOmega Sig N r => ω.1 = x)).card = 2 ^ r := by
      rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_eq_single x]
      · simp [ZMod.card]
      · intro b _ hb; simp [hb]
      · simp
    rw [this]; push_cast; field_simp
  simp only [hp, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, negMulLog]
  push_cast
  rw [one_div, Real.log_inv, Real.log_pow]
  field_simp

/-- **Randomized footprint law, general tasks (incl. `S5` state tracking).** With `r` private
seed bits, `I[X; C] ≥ (⌈N/k⌉ - 1) · log |Σ| - r · log 2`. -/
theorem GScheme.mutualInfo_lower_bound [Nontrivial Sig] {k r D : ℕ} (hk : 0 < k)
    (τ : (Fin r → ZMod 2) → GScheme Sig N Tok Y) (hL : ∀ ρ, GScheme.Local k (τ ρ))
    (hP : ∀ ρ, GScheme.PrivateRead ∅ (τ ρ)) {F : GInp Sig N → Y} (hF : CoordInjective F)
    (hC : ∀ ρ x, GScheme.eval (τ ρ) x = F x)
    (hD : ∀ ρ x, (GScheme.transcript (τ ρ) x).length ≤ D) :
    ((N + k - 1) / k - 1 : ℕ) * Real.log (Fintype.card Sig) - r * Real.log 2 ≤
      mi (gunif Sig N r) (fun ω : GOmega Sig N r => ω.1)
        (fun ω : GOmega Sig N r => pad D (GScheme.transcript (τ ω.2) ω.1)) := by
  have hS : (0 : ℝ) < Fintype.card Sig := by exact_mod_cast Fintype.card_pos
  set M := (N + k - 1) / k - 1
  set C := fun ω : GOmega Sig N r => pad D (GScheme.transcript (τ ω.2) ω.1)
  set q := Fintype.card Sig
  have hfib : ∀ (ρ : Fin r → ZMod 2) (c : Fin D → Option Tok),
      (univ.filter (fun x : GInp Sig N => pad D (GScheme.transcript (τ ρ) x) = c)).card * q ^ M ≤
        q ^ N := by
    intro ρ c
    rcases (univ.filter (fun x : GInp Sig N => pad D (GScheme.transcript (τ ρ) x) = c)).eq_empty_or_nonempty
      with h | ⟨x0, hx0⟩
    · simp [h]
    · have hsub : univ.filter (fun x : GInp Sig N => pad D (GScheme.transcript (τ ρ) x) = c) ⊆
          univ.filter (fun x : GInp Sig N =>
            GScheme.transcript (τ ρ) x = GScheme.transcript (τ ρ) x0) := by
        intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx hx0 ⊢
        exact pad_inj (hD ρ x) (hD ρ x0) (hx.trans hx0.symm)
      exact le_trans (Nat.mul_le_mul_right _ (card_le_card hsub))
        (GScheme.transcript_fiber_le (τ ρ) hk (hL ρ) (hP ρ) hF (hC ρ) x0)
  have hprC : ∀ ω, pr (gunif Sig N r) C (C ω) ≤ 1 / (q : ℝ) ^ M := by
    intro ω
    rw [pr_gunif]
    have hcount : ((univ.filter (fun ω' => C ω' = C ω)).card : ℝ) =
        ∑ ρ : Fin r → ZMod 2, ((univ.filter (fun x : GInp Sig N =>
          pad D (GScheme.transcript (τ ρ) x) = C ω)).card : ℝ) := by
      rw [Finset.card_filter]
      push_cast
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro ρ _
      rw [Finset.card_filter]; push_cast; rfl
    rw [hcount]
    have hb : ∀ ρ : Fin r → ZMod 2, ((univ.filter (fun x : GInp Sig N =>
        pad D (GScheme.transcript (τ ρ) x) = C ω)).card : ℝ) ≤ (q : ℝ) ^ N / (q : ℝ) ^ M := by
      intro ρ
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast hfib ρ (C ω)
    calc (∑ ρ : Fin r → ZMod 2, ((univ.filter (fun x : GInp Sig N =>
          pad D (GScheme.transcript (τ ρ) x) = C ω)).card : ℝ)) / ((q : ℝ) ^ N * 2 ^ r)
        ≤ (∑ _ρ : Fin r → ZMod 2, (q : ℝ) ^ N / (q : ℝ) ^ M) / ((q : ℝ) ^ N * 2 ^ r) := by
          apply div_le_div_of_nonneg_right (Finset.sum_le_sum (fun ρ _ => hb ρ)) (by positivity)
      _ = 1 / (q : ℝ) ^ M := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast; field_simp
  have hHC : (M : ℝ) * Real.log q ≤ H (gunif Sig N r) C := by
    have := H_ge_of_pr_le (gunif Sig N r) C (q := 1 / (q : ℝ) ^ M) (by positivity)
      (fun ω _ => hprC ω)
    rwa [one_div, Real.log_inv, neg_neg, Real.log_pow] at this
  have hHXC : H (gunif Sig N r) (fun ω => ((ω.1 : GInp Sig N), C ω)) ≤
      N * Real.log q + r * Real.log 2 := by
    rw [← H_gunif_id r]; exact H_le_H_id _ _
  have hHX := H_gX (Sig := Sig) (N := N) r
  unfold mi
  rw [hHX]
  linarith

/-- **`S5` state tracking, Shannon form.** `I[X; C] ≥ (⌈N/k⌉ - 1) · log 120 - r · log 2`. -/
theorem s5_mutualInfo_lower_bound {k r D : ℕ} (hk : 0 < k)
    (τ : (Fin r → ZMod 2) → GScheme (Equiv.Perm (Fin 5)) N Tok (Equiv.Perm (Fin 5)))
    (hL : ∀ ρ, GScheme.Local k (τ ρ)) (hP : ∀ ρ, GScheme.PrivateRead ∅ (τ ρ))
    (hC : ∀ ρ x, GScheme.eval (τ ρ) x = (List.ofFn x).prod)
    (hD : ∀ ρ x, (GScheme.transcript (τ ρ) x).length ≤ D) :
    ((N + k - 1) / k - 1 : ℕ) * Real.log 120 - r * Real.log 2 ≤
      mi (gunif (Equiv.Perm (Fin 5)) N r) (fun ω => ω.1)
        (fun ω => pad D (GScheme.transcript (τ ω.2) ω.1)) := by
  have h := GScheme.mutualInfo_lower_bound hk τ hL hP groupProd_coordInjective hC hD
  have hc : (Fintype.card (Equiv.Perm (Fin 5)) : ℝ) = 120 := by
    rw [Fintype.card_perm, Fintype.card_fin]; norm_num [Nat.factorial]
  rwa [hc] at h

end GeneralEntropy

/-! ### Matching construction for group word problems (`S5`): chunked running product -/

section RunningProduct

open CoTFootprint.FiniteEntropy Real

variable {G : Type} [Group G] [Fintype G] [DecidableEq G] (k : ℕ)

/-- product of the `j`-th chunk (positions `j·k, …, j·k + k - 1`), in order -/
def gcprod (j : ℕ) (x : GInp G N) : G := (((List.ofFn x).drop (j * k)).take k).prod

/-- running-product scheme: step `j` emits the prefix product through chunk `j` -/
def rpg : ℕ → ℕ → G → GScheme G N G G
  | 0, j, acc => .answer (chunk k j) (fun x => acc * gcprod k j x)
  | n + 1, j, acc => .step (chunk k j) (fun x => acc * gcprod k j x) (fun c => rpg n (j + 1) c)

/-- the deterministic running-product reader (`⌈N/k⌉ - 1` CoT steps) -/
def runningProduct : GScheme G N G G := rpg (N := N) k ((N + k - 1) / k - 1) 0 1

variable {k}

lemma gcprod_dependsOn (j : ℕ) (acc : G) :
    GDependsOn (chunk (N := N) k j) (fun x : GInp G N => acc * gcprod k j x) := by
  intro x y h
  simp only [gcprod]
  congr 2
  apply List.ext_getElem (by simp)
  intro t h1 h2
  simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  have hlt : j * k + t < N := by simp at h1; omega
  have htk : t < k := by simp at h1; omega
  apply h
  simp only [chunk, mem_filter, mem_univ, true_and]
  have hk : 0 < k := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt htk, zero_add]

lemma rpg_local (hk : 0 < k) : ∀ n j (acc : G), GScheme.Local k (rpg (N := N) k n j acc) := by
  intro n; induction n with
  | zero => intro j acc; exact ⟨card_chunk_le hk j, gcprod_dependsOn j acc⟩
  | succ n ih => intro j acc; exact ⟨card_chunk_le hk j, gcprod_dependsOn j acc, fun c => ih _ _⟩

lemma rpg_eval (x : GInp G N) : ∀ n j (acc : G),
    GScheme.eval (rpg (N := N) k n j acc) x =
      acc * (((List.ofFn x).drop (j * k)).take ((n + 1) * k)).prod := by
  intro n; induction n with
  | zero => intro j acc; simp [rpg, GScheme.eval, gcprod]
  | succ n ih =>
    intro j acc
    show GScheme.eval (rpg k n (j + 1) (acc * gcprod k j x)) x = _
    rw [ih, gcprod, mul_assoc, ← List.prod_append]
    congr 2
    rw [show (n + 1 + 1) * k = k + (n + 1) * k by ring, List.take_add, List.drop_drop]
    congr 3; ring

lemma rpg_length (x : GInp G N) : ∀ n j (acc : G),
    (GScheme.transcript (rpg (N := N) k n j acc) x).length = n := by
  intro n; induction n with
  | zero => intro j acc; rfl
  | succ n ih => intro j acc; simp [rpg, GScheme.transcript, ih]

lemma rpg_avoids (i : Fin N) : ∀ n j (acc : G), i.val / k < j →
    GScheme.Avoids i (rpg (N := N) k n j acc) := by
  intro n; induction n with
  | zero => intro j acc h; simp [rpg, GScheme.Avoids, chunk]; omega
  | succ n ih => intro j acc h; exact ⟨by simp [chunk]; omega, fun c => ih _ _ (by omega)⟩

lemma rpg_privateRead (hk : 0 < k) : ∀ n j (acc : G) (Q : Finset (Fin N)),
    (∀ i ∈ Q, i.val / k < j) → j + n < (N + k - 1) / k →
      GScheme.PrivateRead Q (rpg (N := N) k n j acc) := by
  intro n; induction n with
  | zero => intro j acc Q _ _; trivial
  | succ n ih =>
    intro j acc Q hQ hj
    have hjN : j * k < N := by
      have h1 := (Nat.le_div_iff_mul_le hk).mp (show j + 1 ≤ (N + k - 1) / k by omega)
      have : (j + 1) * k = j * k + k := by ring
      omega
    refine ⟨Or.inr ⟨⟨j * k, hjN⟩, ?_, ?_, ?_⟩, fun c => ih _ _ _ ?_ (by omega)⟩
    · simp [chunk, Nat.mul_div_cancel _ hk]
    · intro hmem; have := hQ _ hmem; simp [Nat.mul_div_cancel _ hk] at this
    · intro c; apply rpg_avoids; simp [Nat.mul_div_cancel _ hk]
    · intro i hi; rcases mem_union.mp hi with h | h
      · have := hQ i h; omega
      · simp [chunk] at h; omega

/-- **Construction (groups).** The running-product reader is `k`-local, private-read, solves the
word problem and emits exactly `⌈N/k⌉ - 1` tokens. -/
theorem runningProduct_spec (hk : 0 < k) (hN : 0 < N) :
    GScheme.Local k (runningProduct (G := G) (N := N) k) ∧
      GScheme.PrivateRead ∅ (runningProduct (G := G) (N := N) k) ∧
      (∀ x, GScheme.eval (runningProduct (G := G) (N := N) k) x = (List.ofFn x).prod) ∧
      ∀ x, (GScheme.transcript (runningProduct (G := G) (N := N) k) x).length = (N + k - 1) / k - 1 := by
  have hm : 1 ≤ (N + k - 1) / k := by rw [Nat.le_div_iff_mul_le hk]; omega
  refine ⟨rpg_local hk _ _ _, rpg_privateRead hk _ _ _ ∅ (by simp) (by omega), ?_,
    fun x => rpg_length x _ _ _⟩
  intro x
  unfold runningProduct
  rw [rpg_eval, one_mul, zero_mul, List.drop_zero, Nat.sub_add_cancel hm]
  rw [List.take_of_length_le]
  simp only [List.length_ofFn]
  have h1 := Nat.div_add_mod (N + k - 1) k
  have h2 := Nat.mod_lt (N + k - 1) hk
  rw [mul_comm] at h1
  generalize (N + k - 1) / k * k = P at h1 ⊢
  generalize (N + k - 1) % k = R at h1 h2
  omega

/-- **Exactness for group word problems (`S5`).** The deterministic running-product reader leaks
exactly `I[X; C] = (⌈N/k⌉ - 1) · log |G|`, the minimum over all private-read readers. -/
theorem runningProduct_mutualInfo [Nontrivial G] (hk : 0 < k) (hN : 0 < N) (D : ℕ)
    (hD : (N + k - 1) / k - 1 ≤ D) :
    mi (gunif G N 0) (fun ω : GOmega G N 0 => ω.1)
        (fun ω => pad D (GScheme.transcript (runningProduct (G := G) (N := N) k) ω.1)) =
      ((N + k - 1) / k - 1 : ℕ) * Real.log (Fintype.card G) := by
  set M := (N + k - 1) / k - 1 with hM
  have hspec := runningProduct_spec (G := G) (N := N) hk hN
  have hlow := GScheme.mutualInfo_lower_bound (r := 0) (D := D) hk
    (fun _ => runningProduct (G := G) (N := N) k) (fun _ => hspec.1) (fun _ => hspec.2.1)
    groupProd_coordInjective (fun _ x => hspec.2.2.1 x) (fun _ x => by rw [hspec.2.2.2]; exact hD)
  simp only [Nat.cast_zero, zero_mul, sub_zero] at hlow
  -- upper bound: `mi ≤ H(C) ≤ M log |G|`
  set C := fun ω : GOmega G N 0 => pad D (GScheme.transcript (runningProduct (G := G) (N := N) k) ω.1)
  have hHC : H (gunif G N 0) C ≤ M * Real.log (Fintype.card G) := by
    have := H_le_log_card (gunif G N 0) C
      (univ.image (fun v : Fin M → G => pad D (List.ofFn v))) (by
        intro ω
        refine mem_image.mpr ⟨fun i => (GScheme.transcript (runningProduct (G := G) (N := N) k) ω.1).get
          ⟨i, by rw [hspec.2.2.2, ← hM]; exact i.isLt⟩, mem_univ _, ?_⟩
        congr 1
        apply List.ext_get (by simp [hspec.2.2.2, hM]); intro n h1 h2; simp)
    calc _ ≤ Real.log ((univ.image (fun v : Fin M → G => pad D (List.ofFn v))).card) := this
      _ ≤ Real.log ((Fintype.card G : ℝ) ^ M) := by
          apply Real.log_le_log (by exact_mod_cast (Finset.Nonempty.image univ_nonempty _).card_pos)
          have := card_image_le (s := (univ : Finset (Fin M → G)))
            (f := fun v : Fin M → G => pad D (List.ofFn v))
          rw [card_univ, Fintype.card_fun, Fintype.card_fin] at this
          exact_mod_cast this
      _ = M * Real.log (Fintype.card G) := by rw [Real.log_pow]
  have hXC : H (gunif G N 0) (fun ω : GOmega G N 0 => ω.1) ≤
      H (gunif G N 0) (fun ω : GOmega G N 0 => (ω.1, C ω)) :=
    H_comp_le (gunif G N 0) (fun ω : GOmega G N 0 => (ω.1, C ω)) Prod.fst
  have hup : mi (gunif G N 0) (fun ω : GOmega G N 0 => ω.1) C ≤ M * Real.log (Fintype.card G) := by
    unfold mi; linarith
  exact le_antisymm hup hlow

end RunningProduct

end CoTFootprint
