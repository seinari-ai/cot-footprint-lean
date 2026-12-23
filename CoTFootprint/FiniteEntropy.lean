/-
Copyright (c) 2026 Seinari.
Authors: Talya Klinger
-/
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic

/-! # Finite Shannon entropy and nonnegativity of conditional mutual information

All logarithms are natural; divide by `Real.log 2` to convert to bits.
-/

-- Keep the same typeclass parameters across each family of lemmas, including
-- the elementary cases whose proofs do not need all the instances.
set_option linter.unusedSectionVars false

open scoped Classical
open Finset Real

namespace CoTFootprint.FiniteEntropy

/-- a probability law on a finite sample space -/
structure Law (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ p ω
  sum_one : ∑ ω, p ω = 1

variable {Ω : Type*} [Fintype Ω] (L : Law Ω)

section Basic

variable {α β δ : Type*} [Fintype α] [Fintype β] [Fintype δ]

/-- law of a random variable -/
noncomputable def pr (V : Ω → α) (a : α) : ℝ := ∑ ω, if V ω = a then L.p ω else 0

/-- Shannon entropy (nats) -/
noncomputable def H (V : Ω → α) : ℝ := ∑ a, negMulLog (pr L V a)

/-- conditional mutual information `I(A;B|D)` -/
noncomputable def cmi (A : Ω → α) (B : Ω → β) (D : Ω → δ) : ℝ :=
  H L (fun ω => (A ω, D ω)) + H L (fun ω => (B ω, D ω)) - H L (fun ω => (A ω, B ω, D ω)) - H L D

lemma pr_nonneg (V : Ω → α) (a : α) : 0 ≤ pr L V a :=
  Finset.sum_nonneg fun ω _ => by split_ifs <;> simp [L.nonneg]

lemma pr_le_one_aux (V : Ω → α) (ω : Ω) : L.p ω ≤ pr L V (V ω) := by
  unfold pr
  calc L.p ω = (if V ω = V ω then L.p ω else 0) := by simp
    _ ≤ _ := Finset.single_le_sum (f := fun ω' => if V ω' = V ω then L.p ω' else 0)
        (fun ω' _ => by split_ifs <;> simp [L.nonneg]) (Finset.mem_univ ω)

lemma H_eq_omega (V : Ω → α) : H L V = ∑ ω, L.p ω * (-Real.log (pr L V (V ω))) := by
  unfold H
  calc ∑ a, negMulLog (pr L V a) = ∑ a, pr L V a * (-Real.log (pr L V a)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp [negMulLog]
    _ = ∑ a, ∑ ω, (if V ω = a then L.p ω * (-Real.log (pr L V a)) else 0) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        unfold pr
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω _ => ?_
        split_ifs <;> simp
    _ = ∑ ω, ∑ a, (if V ω = a then L.p ω * (-Real.log (pr L V a)) else 0) := Finset.sum_comm
    _ = ∑ ω, L.p ω * (-Real.log (pr L V (V ω))) := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        simp

/-- entropy depends only on which sample points a variable separates -/
lemma H_congr {V : Ω → α} {W : Ω → β} (h : ∀ ω ω', V ω = V ω' ↔ W ω = W ω') : H L V = H L W := by
  rw [H_eq_omega, H_eq_omega]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have : pr L V (V ω) = pr L W (W ω) := by
    unfold pr
    refine Finset.sum_congr rfl fun ω' _ => ?_
    simp only [h ω' ω]
  rw [this]

end Basic

section Gibbs

variable {α β δ : Type*} [Fintype α] [Fintype β] [Fintype δ]

/-- the Gibbs inequality for a finite joint mass function `w` on three coordinates -/
lemma J_nonneg (w : α → β → δ → ℝ) (h0 : ∀ a b c, 0 ≤ w a b c) (h1 : ∑ a, ∑ b, ∑ c, w a b c = 1) :
    0 ≤ ∑ a, ∑ b, ∑ c, w a b c *
      (Real.log (w a b c) + Real.log (∑ a', ∑ b', w a' b' c) - Real.log (∑ b', w a b' c)
        - Real.log (∑ a', w a' b c)) := by
  set mXZ : α → δ → ℝ := fun a c => ∑ b', w a b' c with hX
  set mYZ : β → δ → ℝ := fun b c => ∑ a', w a' b c with hY
  set mZ : δ → ℝ := fun c => ∑ a', ∑ b', w a' b' c with hZ
  have hXn : ∀ a c, 0 ≤ mXZ a c := fun a c => Finset.sum_nonneg fun b _ => h0 a b c
  have hYn : ∀ b c, 0 ≤ mYZ b c := fun b c => Finset.sum_nonneg fun a _ => h0 a b c
  have hZn : ∀ c, 0 ≤ mZ c := fun c => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => h0 a b c
  have hXle : ∀ a b c, w a b c ≤ mXZ a c := fun a b c =>
    Finset.single_le_sum (f := fun b' => w a b' c) (fun b' _ => h0 a b' c) (Finset.mem_univ b)
  have hYle : ∀ a b c, w a b c ≤ mYZ b c := fun a b c =>
    Finset.single_le_sum (f := fun a' => w a' b c) (fun a' _ => h0 a' b c) (Finset.mem_univ a)
  have hZle : ∀ a b c, w a b c ≤ mZ c := fun a b c =>
    le_trans (hXle a b c) (Finset.single_le_sum (f := fun a' => mXZ a' c) (fun a' _ => hXn a' c)
      (Finset.mem_univ a))
  have term : ∀ a b c, w a b c - mXZ a c * mYZ b c / mZ c ≤ w a b c *
      (Real.log (w a b c) + Real.log (mZ c) - Real.log (mXZ a c) - Real.log (mYZ b c)) := by
    intro a b c
    rcases (h0 a b c).eq_or_lt with h | h
    · rw [← h]
      simp only [zero_mul, zero_sub, neg_nonpos]
      exact div_nonneg (mul_nonneg (hXn a c) (hYn b c)) (hZn c)
    · have hx : 0 < mXZ a c := lt_of_lt_of_le h (hXle a b c)
      have hy : 0 < mYZ b c := lt_of_lt_of_le h (hYle a b c)
      have hz : 0 < mZ c := lt_of_lt_of_le h (hZle a b c)
      have hlog : Real.log (w a b c) + Real.log (mZ c) - Real.log (mXZ a c) - Real.log (mYZ b c)
          = Real.log ((w a b c * mZ c) / (mXZ a c * mYZ b c)) := by
        rw [Real.log_div (by positivity) (by positivity), Real.log_mul h.ne' hz.ne',
          Real.log_mul hx.ne' hy.ne']
        ring
      rw [hlog]
      have := Real.one_sub_inv_le_log_of_pos (x := (w a b c * mZ c) / (mXZ a c * mYZ b c)) (by positivity)
      have e : w a b c * (1 - ((w a b c * mZ c) / (mXZ a c * mYZ b c))⁻¹) =
          w a b c - mXZ a c * mYZ b c / mZ c := by
        field_simp
      rw [← e]
      exact mul_le_mul_of_nonneg_left this h.le
  have hsum : ∑ a, ∑ b, ∑ c, mXZ a c * mYZ b c / mZ c = 1 := by
    calc ∑ a, ∑ b, ∑ c, mXZ a c * mYZ b c / mZ c
        = ∑ a, ∑ c, ∑ b, mXZ a c * mYZ b c / mZ c :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ c, ∑ a, ∑ b, mXZ a c * mYZ b c / mZ c := Finset.sum_comm
      _ = ∑ c, mZ c := by
          refine Finset.sum_congr rfl fun c _ => ?_
          have e1 : ∑ a, mXZ a c = mZ c := rfl
          have e2 : ∑ b, mYZ b c = mZ c := by
            simp only [hY, hZ]; exact Finset.sum_comm
          calc ∑ a, ∑ b, mXZ a c * mYZ b c / mZ c
              = (∑ a, mXZ a c) * (∑ b, mYZ b c) / mZ c := by
                rw [Finset.sum_mul_sum, Finset.sum_div]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.sum_div]
            _ = mZ c := by rw [e1, e2]; exact mul_self_div_self _
      _ = 1 := by
          rw [← h1]
          exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
  have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) =>
    Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) => term a b c
  simp only [Finset.sum_sub_distrib] at this
  linarith

variable {Ω : Type*} [Fintype Ω] (L : Law Ω)

lemma sum_pr (V : Ω → α) : ∑ a, pr L V a = 1 := by
  unfold pr
  rw [Finset.sum_comm]
  simp [L.sum_one]

lemma pr_pair_fst (A : Ω → α) (B : Ω → β) (D : Ω → δ) (a : α) (c : δ) :
    pr L (fun ω => (A ω, D ω)) (a, c) = ∑ b, pr L (fun ω => (A ω, B ω, D ω)) (a, b, c) := by
  unfold pr
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : A ω = a ∧ D ω = c
  · simp [Prod.ext_iff, h]
  · rw [if_neg (fun e => h (by simpa [Prod.mk.injEq] using e))]
    symm
    apply Finset.sum_eq_zero
    intro b _
    rw [if_neg]
    intro hb
    simp only [Prod.mk.injEq] at hb
    exact h ⟨hb.1, hb.2.2⟩

lemma pr_pair_snd (A : Ω → α) (B : Ω → β) (D : Ω → δ) (b : β) (c : δ) :
    pr L (fun ω => (B ω, D ω)) (b, c) = ∑ a, pr L (fun ω => (A ω, B ω, D ω)) (a, b, c) := by
  unfold pr
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : B ω = b ∧ D ω = c
  · simp [Prod.ext_iff, h]
  · simp [Prod.ext_iff, h]

lemma pr_marg (A : Ω → α) (B : Ω → β) (D : Ω → δ) (c : δ) :
    pr L D c = ∑ a, ∑ b, pr L (fun ω => (A ω, B ω, D ω)) (a, b, c) := by
  have : ∀ a, pr L (fun ω => (A ω, D ω)) (a, c) = ∑ b, pr L (fun ω => (A ω, B ω, D ω)) (a, b, c) :=
    fun a => pr_pair_fst L A B D a c
  simp only [← this]
  unfold pr
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : D ω = c
  · simp [Prod.ext_iff, h]
  · simp [Prod.ext_iff, h]

theorem cmi_nonneg (A : Ω → α) (B : Ω → β) (D : Ω → δ) : 0 ≤ cmi L A B D := by
  set w : α → β → δ → ℝ := fun a b c => pr L (fun ω => (A ω, B ω, D ω)) (a, b, c) with hw
  have h0 : ∀ a b c, 0 ≤ w a b c := fun a b c => pr_nonneg L _ _
  have h1 : ∑ a, ∑ b, ∑ c, w a b c = 1 := by
    have := sum_pr L (fun ω => (A ω, B ω, D ω))
    rw [Fintype.sum_prod_type] at this
    simpa [Fintype.sum_prod_type] using this
  have key := J_nonneg w h0 h1
  have eXZ : ∀ a c, pr L (fun ω => (A ω, D ω)) (a, c) = ∑ b, w a b c := fun a c => pr_pair_fst L A B D a c
  have eYZ : ∀ b c, pr L (fun ω => (B ω, D ω)) (b, c) = ∑ a, w a b c := fun b c => pr_pair_snd L A B D b c
  have eZ : ∀ c, pr L D c = ∑ a, ∑ b, w a b c := fun c => pr_marg L A B D c
  have S1 : ∀ K : δ → ℝ, ∑ a, ∑ b, ∑ c, w a b c * K c = ∑ c, (∑ a, ∑ b, w a b c) * K c := by
    intro K
    calc ∑ a, ∑ b, ∑ c, w a b c * K c = ∑ a, ∑ c, ∑ b, w a b c * K c :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ c, ∑ a, ∑ b, w a b c * K c := Finset.sum_comm
      _ = _ := by simp [Finset.sum_mul]
  have S2 : ∀ K : α → δ → ℝ, ∑ a, ∑ b, ∑ c, w a b c * K a c = ∑ a, ∑ c, (∑ b, w a b c) * K a c := by
    intro K
    refine Finset.sum_congr rfl fun a _ => ?_
    calc ∑ b, ∑ c, w a b c * K a c = ∑ c, ∑ b, w a b c * K a c := Finset.sum_comm
      _ = _ := by simp [Finset.sum_mul]
  have S3 : ∀ K : β → δ → ℝ, ∑ a, ∑ b, ∑ c, w a b c * K b c = ∑ b, ∑ c, (∑ a, w a b c) * K b c := by
    intro K
    calc ∑ a, ∑ b, ∑ c, w a b c * K b c = ∑ b, ∑ a, ∑ c, w a b c * K b c := Finset.sum_comm
      _ = ∑ b, ∑ c, ∑ a, w a b c * K b c :=
          Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = _ := by simp [Finset.sum_mul]
  have hAD : H L (fun ω => (A ω, D ω)) = - ∑ a, ∑ c, (∑ b, w a b c) * Real.log (∑ b, w a b c) := by
    unfold H
    rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [eXZ]; simp [negMulLog]
  have hBD : H L (fun ω => (B ω, D ω)) = - ∑ b, ∑ c, (∑ a, w a b c) * Real.log (∑ a, w a b c) := by
    unfold H
    rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [eYZ]; simp [negMulLog]
  have hABD : H L (fun ω => (A ω, B ω, D ω)) = - ∑ a, ∑ b, ∑ c, w a b c * Real.log (w a b c) := by
    unfold H
    rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [negMulLog, hw]
  have hD : H L D = - ∑ c, (∑ a, ∑ b, w a b c) * Real.log (∑ a, ∑ b, w a b c) := by
    unfold H
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [eZ]; simp [negMulLog]
  have expand : ∑ a, ∑ b, ∑ c, w a b c * (Real.log (w a b c) + Real.log (∑ a', ∑ b', w a' b' c)
      - Real.log (∑ b', w a b' c) - Real.log (∑ a', w a' b c))
      = (∑ a, ∑ b, ∑ c, w a b c * Real.log (w a b c)) + ∑ c, (∑ a, ∑ b, w a b c) * Real.log (∑ a, ∑ b, w a b c)
        - ∑ a, ∑ c, (∑ b, w a b c) * Real.log (∑ b, w a b c)
        - ∑ b, ∑ c, (∑ a, w a b c) * Real.log (∑ a, w a b c) := by
    have e : ∀ a b c, w a b c * (Real.log (w a b c) + Real.log (∑ a', ∑ b', w a' b' c)
      - Real.log (∑ b', w a b' c) - Real.log (∑ a', w a' b c))
      = w a b c * Real.log (w a b c) + w a b c * Real.log (∑ a', ∑ b', w a' b' c)
        - w a b c * Real.log (∑ b', w a b' c) - w a b c * Real.log (∑ a', w a' b c) := fun a b c => by ring
    simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [S1 (fun c => Real.log (∑ a', ∑ b', w a' b' c)), S2 (fun a c => Real.log (∑ b', w a b' c)),
      S3 (fun b c => Real.log (∑ a', w a' b c))]
  have : cmi L A B D = ∑ a, ∑ b, ∑ c, w a b c * (Real.log (w a b c) + Real.log (∑ a', ∑ b', w a' b' c)
      - Real.log (∑ b', w a b' c) - Real.log (∑ a', w a' b c)) := by
    rw [expand]; unfold cmi; rw [hAD, hBD, hABD, hD]; ring
  rw [this]; exact key

end Gibbs

/-- mutual information `I(A;B)` -/
noncomputable def mi {α β : Type*} [Fintype α] [Fintype β] (A : Ω → α) (B : Ω → β) : ℝ :=
  H L A + H L B - H L (fun ω => (A ω, B ω))

/-- conditional entropy `H(A|D)` -/
noncomputable def Hc {α δ : Type*} [Fintype α] [Fintype δ] (A : Ω → α) (D : Ω → δ) : ℝ :=
  H L (fun ω => (A ω, D ω)) - H L D

/-- `I(A;A|B) = H(A|B)` -/
theorem cmi_self_left {α β : Type*} [Fintype α] [Fintype β] (A : Ω → α) (B : Ω → β) :
    cmi L A A B = Hc L A B := by
  have e : H L (fun ω => (A ω, A ω, B ω)) = H L (fun ω => (A ω, B ω)) :=
    H_congr L (fun ω ω' => by simp only [Prod.mk.injEq]; tauto)
  unfold cmi Hc; rw [e]; ring

end CoTFootprint.FiniteEntropy
