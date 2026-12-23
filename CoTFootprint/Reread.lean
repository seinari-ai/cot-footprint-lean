/-
Copyright (c) 2026 Seinari.
Authors: Talya Klinger
-/
import CoTFootprint.Footprint

/-!
# The general footprint law for re-reading `k`-local readers

`CoTFootprint.Footprint` proves the exact per-transcript law `Pr[C = c] ≤ 2^{-(⌈N/k⌉-1)}` for
*tree-uniform private-read* readers and shows by an explicit counterexample (`reread_counterexample`) that this
per-transcript law fails once steps may re-read positions. Here we prove the Shannon form of the
footprint law for **all** adaptive `k`-local readers, re-reading allowed:

  `H(C) ≥ (N/k - 1) bits`   and, with an `r`-bit private seed,   `I(X;C) ≥ N/k - 1 - r` bits.

This matches the chunked running-parity construction (`runningParity_mutualInfo`, exactly
`max(0, ⌈N/k⌉ - 1 - r)` bits) up to rounding: exact when `k ∣ N`, within one bit otherwise.

**Proof (edge cutting).** Direct every hypercube edge `(x, x ⊕ e_i)` and follow both ends down the
scheme. Either they separate at a step whose read set contains `i` (the step's token only depends
on its read set), or they reach the same answer step, which must then read `i` (parity differs).
At an answer step at most `k |A|` edges survive. At a step that splits `A` into token classes
`A_t`, the edges leaving `A_t` number at most `k·min(|A_t|, |A| - |A_t|)`, and
`|A_t| log(|A|/|A_t|) ≥ min(|A_t|, |A| - |A_t|) · log 2` (concavity of `log` on `[1,2]`).
Summing with the chain rule for the transcript entropy gives
`N 2^N log 2 ≤ k · (2^N H(C)) + k 2^N log 2`.
-/

open Finset
open scoped Classical

namespace CoTFootprint

namespace Scheme

noncomputable section

variable {N : ℕ} {Tok : Type}

/-- the scheme answers parity correctly on every input in `A` -/
def CorrectOn (τ : Scheme N Tok) (A : Finset (Inp N)) : Prop := ∀ x ∈ A, eval τ x = parity x

/-- directed hypercube edges with both ends in `A` -/
def edgeSet (A : Finset (Inp N)) : Finset (Inp N × Fin N) :=
  (A ×ˢ (univ : Finset (Fin N))).filter (fun p => flip p.1 p.2 ∈ A)

/-- transcript class of `x` inside `A` -/
def cls (τ : Scheme N Tok) (A : Finset (Inp N)) (x : Inp N) : Finset (Inp N) :=
  A.filter (fun y => transcript τ y = transcript τ x)

/-- unnormalised transcript entropy on `A` (nats): `∑_{x∈A} log(|A| / |class of x|)`, i.e.
`|A| · H(C | X ∈ A)` for `X` uniform on `A`. -/
noncomputable def ent (τ : Scheme N Tok) (A : Finset (Inp N)) : ℝ :=
  ∑ x ∈ A, (Real.log A.card - Real.log (cls τ A x).card)

/-- token class `A_t` -/
def tokCls (f : Inp N → Tok) (A : Finset (Inp N)) (t : Tok) : Finset (Inp N) :=
  A.filter (fun x => f x = t)

/-- node inequality: `c ≤ k b`, `c ≤ k (a - b)` imply `c log 2 ≤ k b (log a - log b)`. -/
lemma node_ineq {a b c k : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) (hk : 0 ≤ k) (hc1 : c ≤ k * b)
    (hc2 : c ≤ k * (a - b)) : c * Real.log 2 ≤ k * b * (Real.log a - Real.log b) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases hb.eq_or_lt with h0 | hbpos
  · subst h0; simp at hc1 ⊢; nlinarith
  have hapos : 0 < a := lt_of_lt_of_le hbpos hba
  by_cases h2 : 2 * b ≤ a
  · have : Real.log 2 ≤ Real.log a - Real.log b := by
      have := Real.log_le_log (by positivity) h2
      rw [Real.log_mul (by norm_num) hbpos.ne'] at this; linarith
    have hkb : 0 ≤ k * b := by positivity
    calc c * Real.log 2 ≤ k * b * Real.log 2 := mul_le_mul_of_nonneg_right hc1 hl2.le
      _ ≤ _ := mul_le_mul_of_nonneg_left this hkb
  · push Not at h2
    set u := a / b with hu
    have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ hbpos]; linarith
    have hu2 : u ≤ 2 := by rw [hu, div_le_iff₀ hbpos]; linarith
    -- concavity of log on [1,2]: (2-u) log 1 + (u-1) log 2 ≤ log u
    have hcv : (2 - u) • Real.log 1 + (u - 1) • Real.log 2 ≤
        Real.log ((2 - u) • (1:ℝ) + (u - 1) • (2:ℝ)) :=
      strictConcaveOn_log_Ioi.concaveOn.2 (by norm_num) (by norm_num) (by linarith) (by linarith)
        (by ring)
    simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hcv
    have harg : (2 - u) * 1 + (u - 1) * 2 = u := by ring
    rw [harg] at hcv
    have hlogu : Real.log u = Real.log a - Real.log b := by
      rw [hu, Real.log_div hapos.ne' hbpos.ne']
    rw [hlogu] at hcv
    have hub : (u - 1) * b = a - b := by rw [hu]; field_simp
    have hkb : 0 ≤ k * b := by positivity
    calc c * Real.log 2 ≤ k * (a - b) * Real.log 2 := mul_le_mul_of_nonneg_right hc2 hl2.le
      _ = k * b * ((u - 1) * Real.log 2) := by rw [← hub]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcv hkb

lemma mem_S_of_ne {S : Finset (Fin N)} {β : Type*} {f : Inp N → β} (hf : DependsOn S f)
    {x : Inp N} {i : Fin N} (h : f (flip x i) ≠ f x) : i ∈ S := by
  by_contra hi; exact h (hf.flip_eq x hi)

lemma card_edgeSet_answer {S : Finset (Fin N)} {g : Inp N → ZMod 2} {k : ℕ} (hS : S.card ≤ k)
    (hg : DependsOn S g) (A : Finset (Inp N)) (hC : CorrectOn (answer S g : Scheme N Tok) A) :
    (edgeSet A).card ≤ k * A.card := by
  have hsub : edgeSet A ⊆ A ×ˢ S := by
    intro p hp
    simp only [edgeSet, mem_filter, mem_product, mem_univ, and_true] at hp
    refine mem_product.2 ⟨hp.1, ?_⟩
    apply mem_S_of_ne hg
    intro h
    have h1 := hC _ hp.2
    have h2 := hC _ hp.1
    simp only [eval] at h1 h2
    exact parity_flip_ne p.1 p.2 (by rw [← h1, ← h2]; exact h)
  calc (edgeSet A).card ≤ (A ×ˢ S).card := card_le_card hsub
    _ = A.card * S.card := card_product _ _
    _ ≤ A.card * k := Nat.mul_le_mul_left _ hS
    _ = k * A.card := mul_comm _ _

lemma ent_answer (S : Finset (Fin N)) (g : Inp N → ZMod 2) (A : Finset (Inp N)) :
    ent (answer S g : Scheme N Tok) A = 0 := by
  unfold ent; apply sum_eq_zero; intro x _
  have : cls (answer S g : Scheme N Tok) A x = A := by
    unfold cls; apply filter_true_of_mem; intro y _; simp [transcript]
  rw [this, sub_self]

lemma cls_step (S : Finset (Fin N)) (f : Inp N → Tok) (nx : Tok → Scheme N Tok)
    (A : Finset (Inp N)) (x : Inp N) :
    cls (step S f nx) A x = cls (nx (f x)) (tokCls f A (f x)) x := by
  ext y
  simp only [cls, tokCls, mem_filter, transcript, List.cons.injEq]
  constructor
  · rintro ⟨hy, h1, h2⟩; refine ⟨⟨hy, h1⟩, ?_⟩; rw [h1] at h2; exact h2
  · rintro ⟨⟨hy, h1⟩, h2⟩; refine ⟨hy, h1, ?_⟩; rw [h1]; exact h2

variable [Fintype Tok]

/-- chain rule: transcript entropy = token entropy + average entropy of the continuations -/
lemma ent_step (S : Finset (Fin N)) (f : Inp N → Tok) (nx : Tok → Scheme N Tok)
    (A : Finset (Inp N)) :
    ent (step S f nx) A = ∑ x ∈ A, (Real.log A.card - Real.log (tokCls f A (f x)).card) +
      ∑ t, ent (nx t) (tokCls f A t) := by
  have h2 : ∑ t, ent (nx t) (tokCls f A t) = ∑ x ∈ A, (Real.log (tokCls f A (f x)).card -
      Real.log (cls (nx (f x)) (tokCls f A (f x)) x).card) := by
    unfold ent
    rw [← sum_fiberwise A f (fun x => Real.log (tokCls f A (f x)).card -
      Real.log (cls (nx (f x)) (tokCls f A (f x)) x).card)]
    apply sum_congr rfl; intro t _
    apply sum_congr rfl; intro x hx
    have : f x = t := (mem_filter.1 hx).2
    rw [this]
  rw [h2, ← sum_add_distrib]
  unfold ent
  apply sum_congr rfl; intro x _
  rw [cls_step]; ring

/-- tokens of class `t` whose flip leaves the class (but stays in `A`) -/
def crossSet (f : Inp N → Tok) (A : Finset (Inp N)) (t : Tok) : Finset (Inp N × Fin N) :=
  (tokCls f A t ×ˢ (univ : Finset (Fin N))).filter
    (fun p => flip p.1 p.2 ∈ A ∧ f (flip p.1 p.2) ≠ t)

lemma edgeSet_le (f : Inp N → Tok) (A : Finset (Inp N)) :
    (edgeSet A).card ≤ ∑ t, ((edgeSet (tokCls f A t)).card + (crossSet f A t).card) := by
  rw [card_eq_sum_card_fiberwise (f := fun p : Inp N × Fin N => f p.1) (t := univ)
    (fun _ _ => mem_coe.2 (mem_univ _))]
  apply sum_le_sum; intro t _
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro p hp
  simp only [mem_filter, edgeSet, crossSet, tokCls, mem_product, mem_univ, and_true,
    mem_union] at hp ⊢
  obtain ⟨⟨hx, hfx⟩, hft⟩ := hp
  by_cases h : f (flip p.1 p.2) = t
  · left; exact ⟨⟨hx, hft⟩, hfx, h⟩
  · right; exact ⟨⟨hx, hft⟩, hfx, h⟩

omit [Fintype Tok] in
lemma cross_le_left {S : Finset (Fin N)} {f : Inp N → Tok} {k : ℕ} (hS : S.card ≤ k)
    (hf : DependsOn S f) (A : Finset (Inp N)) (t : Tok) :
    (crossSet f A t).card ≤ k * (tokCls f A t).card := by
  have hsub : crossSet f A t ⊆ tokCls f A t ×ˢ S := by
    intro p hp
    simp only [crossSet, mem_filter, mem_product, mem_univ, and_true] at hp
    refine mem_product.2 ⟨hp.1, mem_S_of_ne hf (x := p.1) ?_⟩
    have : f p.1 = t := (mem_filter.1 hp.1).2
    rw [this]; exact hp.2.2
  calc _ ≤ (tokCls f A t ×ˢ S).card := card_le_card hsub
    _ = (tokCls f A t).card * S.card := card_product _ _
    _ ≤ (tokCls f A t).card * k := Nat.mul_le_mul_left _ hS
    _ = _ := mul_comm _ _

omit [Fintype Tok] in
lemma cross_le_right {S : Finset (Fin N)} {f : Inp N → Tok} {k : ℕ} (hS : S.card ≤ k)
    (hf : DependsOn S f) (A : Finset (Inp N)) (t : Tok) :
    (crossSet f A t).card ≤ k * (A.filter (fun x => ¬ f x = t)).card := by
  have h : (crossSet f A t).card ≤ ((A.filter (fun x => ¬ f x = t)) ×ˢ S).card := by
    apply card_le_card_of_injOn (fun p => (flip p.1 p.2, p.2))
    · intro p hp
      simp only [crossSet, tokCls, mem_coe, mem_filter, mem_product, mem_univ, and_true] at hp ⊢
      refine ⟨⟨hp.2.1, hp.2.2⟩, mem_S_of_ne hf (x := p.1) ?_⟩
      rw [hp.1.2]; exact hp.2.2
    · intro p _ q _ hpq
      simp only [Prod.mk.injEq] at hpq
      obtain ⟨h1, h2⟩ := hpq
      have := congrArg (fun z => flip z p.2) h1
      simp only [flip_flip] at this
      rw [h2, flip_flip] at this
      exact Prod.ext this h2
  rw [card_product] at h
  calc _ ≤ _ := h
    _ ≤ (A.filter (fun x => ¬ f x = t)).card * k := Nat.mul_le_mul_left _ hS
    _ = _ := mul_comm _ _

/-- **Edge–entropy inequality** (any adaptive `k`-local scheme, re-reading allowed): on any set
`A` where the scheme is correct, `#edges(A) · log 2 ≤ k · ent(A) + k |A| log 2`. -/
theorem edge_entropy {k : ℕ} (τ : Scheme N Tok) (hL : Local k τ) (A : Finset (Inp N))
    (hC : CorrectOn τ A) :
    ((edgeSet A).card : ℝ) * Real.log 2 ≤ k * ent τ A + k * A.card * Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  induction τ generalizing A with
  | answer S g =>
    rw [ent_answer, mul_zero, zero_add]
    have h := card_edgeSet_answer hL.1 hL.2 A hC
    have h' : ((edgeSet A).card : ℝ) ≤ k * A.card := by exact_mod_cast h
    exact mul_le_mul_of_nonneg_right h' hl2.le
  | step S f nx ih =>
    obtain ⟨hS, hf, hnx⟩ := hL
    have hCt : ∀ t, CorrectOn (nx t) (tokCls f A t) := by
      intro t x hx
      have hx' := mem_filter.1 hx
      have := hC x hx'.1
      simp only [eval] at this
      rw [hx'.2] at this; exact this
    have hIH := fun t => ih t (hnx t) (tokCls f A t) (hCt t)
    have hnode : ∀ t, ((crossSet f A t).card : ℝ) * Real.log 2 ≤
        k * (tokCls f A t).card * (Real.log A.card - Real.log (tokCls f A t).card) := by
      intro t
      have hsplit : (tokCls f A t).card + (A.filter (fun x => ¬ f x = t)).card = A.card :=
        card_filter_add_card_filter_not _
      have hsplitR : ((tokCls f A t).card : ℝ) + (A.filter (fun x => ¬ f x = t)).card =
          A.card := by exact_mod_cast hsplit
      apply node_ineq (by positivity) ?_ (by positivity) ?_ ?_
      · linarith [(Nat.cast_nonneg (A.filter (fun x => ¬ f x = t)).card : (0:ℝ) ≤ _)]
      · exact_mod_cast cross_le_left hS hf A t
      · have := cross_le_right hS hf A t
        have h' : ((crossSet f A t).card : ℝ) ≤ k * (A.filter (fun x => ¬ f x = t)).card := by
          exact_mod_cast this
        rw [← hsplitR]; ring_nf; ring_nf at h'; linarith
    have hfib : ∑ x ∈ A, (Real.log A.card - Real.log (tokCls f A (f x)).card) =
        ∑ t, ((tokCls f A t).card * (Real.log A.card - Real.log (tokCls f A t).card)) := by
      rw [← sum_fiberwise' A f (fun t => Real.log A.card - Real.log (tokCls f A t).card)]
      apply sum_congr rfl; intro t _
      rw [sum_const, nsmul_eq_mul]; rfl
    have hcard : (A.card : ℝ) = ∑ t, ((tokCls f A t).card : ℝ) := by
      exact_mod_cast card_eq_sum_card_fiberwise (f := f) (t := univ)
        (fun _ _ => mem_coe.2 (mem_univ _))
    have hE : ((edgeSet A).card : ℝ) ≤
        ∑ t, (((edgeSet (tokCls f A t)).card : ℝ) + (crossSet f A t).card) := by
      exact_mod_cast edgeSet_le f A
    rw [ent_step, hfib]
    have hsum : ((edgeSet A).card : ℝ) * Real.log 2 ≤ ∑ t, ((k * ent (nx t) (tokCls f A t) +
        k * (tokCls f A t).card * Real.log 2) +
        k * (tokCls f A t).card * (Real.log A.card - Real.log (tokCls f A t).card)) := by
      calc _ ≤ (∑ t, (((edgeSet (tokCls f A t)).card : ℝ) + (crossSet f A t).card)) *
            Real.log 2 := mul_le_mul_of_nonneg_right hE hl2.le
        _ = ∑ t, (((edgeSet (tokCls f A t)).card : ℝ) * Real.log 2 +
            (crossSet f A t).card * Real.log 2) := by
          rw [sum_mul]; apply sum_congr rfl; intro t _; ring
        _ ≤ _ := sum_le_sum (fun t _ => add_le_add (hIH t) (hnode t))
    have hR : ∑ t, ((k * ent (nx t) (tokCls f A t) + k * (tokCls f A t).card * Real.log 2) +
        k * (tokCls f A t).card * (Real.log A.card - Real.log (tokCls f A t).card)) =
        k * (∑ t, ((tokCls f A t).card * (Real.log A.card - Real.log (tokCls f A t).card)) +
          ∑ t, ent (nx t) (tokCls f A t)) +
        k * (∑ t, ((tokCls f A t).card : ℝ)) * Real.log 2 := by
      rw [mul_add, mul_sum, mul_sum, mul_sum, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl; intro t _; ring
    rw [hR, ← hcard] at hsum
    exact hsum

lemma card_edgeSet_univ : (edgeSet (univ : Finset (Inp N))).card = 2 ^ N * N := by
  rw [edgeSet, filter_true_of_mem (fun p _ => mem_univ _), card_product, card_univ, card_univ,
    card_Inp, Fintype.card_fin]

/-- **General footprint law, counting form.** Every correct adaptive `k`-local scheme for parity
(re-reading allowed) has `∑_x log(2^N / |class(x)|) ≥ 2^N (N/k - 1) log 2`, i.e. the transcript
of a uniform input carries at least `N/k - 1` bits. -/
theorem ent_lower_bound {k : ℕ} (hk : 0 < k) (τ : Scheme N Tok) (hL : Local k τ)
    (hC : Computes τ) :
    ((N : ℝ) / k - 1) * Real.log 2 * 2 ^ N ≤ ent τ univ := by
  have h := edge_entropy τ hL univ (fun x _ => hC x)
  rw [card_edgeSet_univ, card_univ, card_Inp] at h
  push_cast at h
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have e : ((N : ℝ) / k - 1) * Real.log 2 * 2 ^ N =
      ((2 : ℝ) ^ N * N * Real.log 2 - k * 2 ^ N * Real.log 2) / k := by
    field_simp
  rw [e, div_le_iff₀ hkpos]
  linarith

end

end Scheme

/-! ## Shannon form with a private seed (re-reading allowed) -/

section ShannonReread

open CoTFootprint.FiniteEntropy

variable {N : ℕ} {Tok : Type} [Fintype Tok]

lemma fiber_pair_eq {r D : ℕ} (τ : (Fin r → ZMod 2) → Scheme N Tok)
    (hD : ∀ ρ x, (Scheme.transcript (τ ρ) x).length ≤ D) (ω : Omega N r) :
    univ.filter (fun ω' : Omega N r => (pad D (Scheme.transcript (τ ω'.2) ω'.1), ω'.2) =
      (pad D (Scheme.transcript (τ ω.2) ω.1), ω.2)) =
      Scheme.cls (τ ω.2) univ ω.1 ×ˢ {ω.2} := by
  ext ⟨x', ρ'⟩
  simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, mem_product, Scheme.cls,
    mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    subst h2
    exact ⟨pad_inj (hD _ _) (hD _ _) h1, rfl⟩
  · rintro ⟨h1, h2⟩
    subst h2
    exact ⟨by rw [h1], rfl⟩

/-- `H(C, R) ≥ (N/k - 1 + r)` bits for every seeded family of correct `k`-local schemes. -/
theorem H_transcript_seed_lower {k r D : ℕ} (hk : 0 < k) (τ : (Fin r → ZMod 2) → Scheme N Tok)
    (hL : ∀ ρ, Scheme.Local k (τ ρ)) (hC : ∀ ρ, Scheme.Computes (τ ρ))
    (hD : ∀ ρ x, (Scheme.transcript (τ ρ) x).length ≤ D) :
    ((N : ℝ) / k - 1 + r) * Real.log 2 ≤
      H (unif N r) (fun ω : Omega N r => (pad D (Scheme.transcript (τ ω.2) ω.1), ω.2)) := by
  rw [H_eq_omega]
  have hM : (0 : ℝ) < 2 ^ N * 2 ^ r := by positivity
  have hterm : ∀ ω : Omega N r, (unif N r).p ω *
      -Real.log (pr (unif N r) (fun ω : Omega N r => (pad D (Scheme.transcript (τ ω.2) ω.1), ω.2))
        ((fun ω : Omega N r => (pad D (Scheme.transcript (τ ω.2) ω.1), ω.2)) ω)) =
      1 / (2 ^ N * 2 ^ r) * ((Real.log (univ : Finset (Inp N)).card -
        Real.log (Scheme.cls (τ ω.2) univ ω.1).card) + r * Real.log 2) := by
    intro ω
    rw [pr_unif, fiber_pair_eq τ hD ω, card_product, card_singleton, mul_one]
    have hc : (0 : ℝ) < (Scheme.cls (τ ω.2) univ ω.1).card := by
      exact_mod_cast card_pos.2 ⟨ω.1, by simp [Scheme.cls]⟩
    have hp : (unif N r).p ω = 1 / (2 ^ N * 2 ^ r) := by
      show 1 / (Fintype.card (Omega N r) : ℝ) = _
      rw [card_Omega]; push_cast; rfl
    rw [hp, card_univ, card_Inp, Real.log_div hc.ne' hM.ne', Real.log_mul (by positivity)
      (by positivity)]
    push_cast
    rw [Real.log_pow, Real.log_pow]; ring
  simp_rw [hterm]
  rw [← mul_sum, Fintype.sum_prod_type]
  -- swap to sum over seeds outside
  rw [Finset.sum_comm]
  have hseed : ∀ ρ : Fin r → ZMod 2,
      ((N : ℝ) / k - 1 + r) * Real.log 2 * 2 ^ N ≤
        ∑ x : Inp N, ((Real.log (univ : Finset (Inp N)).card -
          Real.log (Scheme.cls (τ ρ) univ x).card) + r * Real.log 2) := by
    intro ρ
    have h := Scheme.ent_lower_bound hk (τ ρ) (hL ρ) (hC ρ)
    unfold Scheme.ent at h
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    simp only [Finset.card_univ, card_Inp] at h ⊢
    push_cast at h ⊢
    linarith
  have hsum := sum_le_sum (fun ρ (_ : ρ ∈ (univ : Finset (Fin r → ZMod 2))) => hseed ρ)
  rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul] at hsum
  have e : ((N : ℝ) / k - 1 + r) * Real.log 2 =
      1 / (2 ^ N * 2 ^ r) * (((2 : ℕ) ^ r : ℕ) * (((N : ℝ) / k - 1 + r) * Real.log 2 * 2 ^ N)) := by
    push_cast; field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

/-- **General footprint law (re-reading allowed).** For every seeded family of correct adaptive
`k`-local schemes for parity with an `r`-bit private seed,
`I(X; C) ≥ (N/k - 1 - r) · log 2`, i.e. `N/k - 1 - r` bits. Exact when `k ∣ N`
(`runningParity_mutualInfo`), within one bit otherwise. -/
theorem mutualInfo_lower_bound_reread {k r D : ℕ} (hk : 0 < k)
    (τ : (Fin r → ZMod 2) → Scheme N Tok) (hL : ∀ ρ, Scheme.Local k (τ ρ))
    (hC : ∀ ρ, Scheme.Computes (τ ρ)) (hD : ∀ ρ x, (Scheme.transcript (τ ρ) x).length ≤ D) :
    ((N : ℝ) / k - 1 - r) * Real.log 2 ≤
      mi (unif N r) (fun ω : Omega N r => ω.1)
        (fun ω : Omega N r => pad D (Scheme.transcript (τ ω.2) ω.1)) := by
  set C := fun ω : Omega N r => pad D (Scheme.transcript (τ ω.2) ω.1)
  have h1 := H_transcript_seed_lower hk τ hL hC hD
  have h2 := mi_nonneg (unif N r) C (fun ω : Omega N r => ω.2)
  have h3 : H (unif N r) (fun ω : Omega N r => ω.2) ≤ r * Real.log 2 := by
    have := H_le_log_card (unif N r) (fun ω : Omega N r => ω.2) univ (fun _ => mem_univ _)
    rwa [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow,
      Real.log_pow, Nat.cast_ofNat] at this
  have hHXC : H (unif N r) (fun ω => (ω.1, C ω)) ≤ (N + r) * Real.log 2 := by
    rw [← H_unif_id r]; exact H_le_H_id _ _
  have hHX := H_X (N := N) r
  unfold mi at h2 ⊢
  rw [hHX]
  linarith

end ShannonReread

end CoTFootprint
