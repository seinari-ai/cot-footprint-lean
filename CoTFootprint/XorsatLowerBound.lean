/-
Copyright (c) 2026 Seinari.
Authors: Talya Klinger
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! # Exact transcript bandwidth for linear systems over the two-element field

The public task is to encode a solution for every consistent right-hand side.
The encoder has arbitrary input access; the decoder receives just the transcript.
-/

open Finset

namespace CoTFootprint.XorsatLowerBound

/-- Number of transcripts with `T` tokens of `b` bits each. -/
theorem cot_transcript_space_card (b T : ℕ) :
    Fintype.card (Fin T → Fin (2 ^ b)) = 2 ^ (b * T) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul]

/-- An **unrestricted adaptive `T`-step Chain of Thought** with `B` bits per step on inputs `X`
and answers `Y`: token `t` is an *arbitrary* function of the full input and the entire previous
transcript; the answer is read off the transcript. -/
structure AdaptiveCoT (X Y : Type*) (T B : ℕ) where
  step : ℕ → X → List (Fin (2 ^ B)) → Fin (2 ^ B)
  decode : (Fin T → Fin (2 ^ B)) → Y

namespace AdaptiveCoT

variable {X Y : Type*} {T B : ℕ} (P : AdaptiveCoT X Y T B)

/-- Tokens emitted before time `t` (oldest first). -/
def hist (x : X) : ℕ → List (Fin (2 ^ B))
  | 0 => []
  | t + 1 => hist x t ++ [P.step t x (hist x t)]

/-- Token emitted at time `t` (depends adaptively on everything before). -/
def token (x : X) (t : ℕ) : Fin (2 ^ B) := P.step t x (P.hist x t)

/-- The `T`-token transcript. -/
def transcript (x : X) : Fin T → Fin (2 ^ B) := fun t => P.token x t

/-- The final answer. -/
def answer (x : X) : Y := P.decode (P.transcript x)

/-- The history really is the list of previously emitted tokens. -/
theorem hist_eq_ofFn (x : X) (t : ℕ) : P.hist x t = List.ofFn (fun s : Fin t => P.token x s) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h : P.hist x (t + 1) = P.hist x t ++ [P.token x t] := rfl
    rw [h, ih, List.ofFn_succ', List.concat_eq_append]
    simp

/-- **Unrestricted adaptive CoT bandwidth lower bound (exact pigeonhole):** if the CoT answers
correctly on a family `F` of instances whose correct-answer sets are pairwise disjoint, then
`|F| ≤ 2 ^ (B * T)`. -/
theorem bandwidth_lower_bound (F : Finset X) (ok : X → Y → Prop)
    (hdisj : ∀ x ∈ F, ∀ x' ∈ F, ∀ y, ok x y → ok x' y → x = x')
    (hcorrect : ∀ x ∈ F, ok x (P.answer x)) : F.card ≤ 2 ^ (B * T) := by
  have h := Finset.card_le_card_of_injOn (t := (univ : Finset (Fin T → Fin (2 ^ B))))
    P.transcript (by intro x _; exact mem_univ _) (by
      intro x hx x' hx' heq
      have hans : P.answer x = P.answer x' := by simp only [answer]; rw [heq]
      exact hdisj x hx x' hx' _ (hcorrect x hx) (hans ▸ hcorrect x' hx'))
  rwa [card_univ, cot_transcript_space_card] at h

/-- Logarithmic (Fano-free) form: `log₂ |F| ≤ B * T`. -/
theorem bandwidth_lower_bound_log (F : Finset X) (ok : X → Y → Prop)
    (hdisj : ∀ x ∈ F, ∀ x' ∈ F, ∀ y, ok x y → ok x' y → x = x')
    (hcorrect : ∀ x ∈ F, ok x (P.answer x)) :
    Real.logb 2 F.card ≤ (B : ℝ) * T := by
  have h := P.bandwidth_lower_bound F ok hdisj hcorrect
  rcases Nat.eq_zero_or_pos F.card with h0 | hpos
  · rw [h0]; simp; positivity
  · have hR : (F.card : ℝ) ≤ (2 : ℝ) ^ (B * T) := by exact_mod_cast h
    calc Real.logb 2 F.card ≤ Real.logb 2 ((2 : ℝ) ^ (B * T)) :=
          Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hpos) hR
      _ = (B : ℝ) * T := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; push_cast; ring

/-- Specialisation to `M = 2 ^ R` instances: `R ≤ B * T`. -/
theorem bandwidth_lower_bound_pow (F : Finset X) (ok : X → Y → Prop) {R : ℕ}
    (hF : F.card = 2 ^ R) (hdisj : ∀ x ∈ F, ∀ x' ∈ F, ∀ y, ok x y → ok x' y → x = x')
    (hcorrect : ∀ x ∈ F, ok x (P.answer x)) : R ≤ B * T := by
  have h := P.bandwidth_lower_bound F ok hdisj hcorrect
  rw [hF] at h
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h

end AdaptiveCoT

/-- The column space of an `𝔽₂` matrix of rank `R` has exactly `2 ^ R` elements. -/
theorem card_range_filter {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) [DecidablePred (· ∈ LinearMap.range A.mulVecLin)] :
    (univ.filter (· ∈ LinearMap.range A.mulVecLin)).card = 2 ^ A.rank := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  have := Fintype.ofFinite (LinearMap.range A.mulVecLin)
  change Nat.card (LinearMap.range A.mulVecLin) = _
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  rfl

/-- **`𝔽₂`-rank transcript lower bound for unrestricted adaptive CoT on XORSAT:** any adaptive
`T`-step, `B`-bit CoT that, given a consistent right-hand side `c`, outputs some solution of
`A x = c`, satisfies `rank_𝔽₂ A ≤ B * T`. The matrix may be hard-wired arbitrarily. -/
theorem xorsat_cot_rank_lower_bound {m n T B : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (P : AdaptiveCoT (Fin m → ZMod 2) (Fin n → ZMod 2) T B)
    (hsolve : ∀ c ∈ LinearMap.range A.mulVecLin, A.mulVec (P.answer c) = c) : A.rank ≤ B * T := by
  classical
  exact P.bandwidth_lower_bound_pow (univ.filter (· ∈ LinearMap.range A.mulVecLin))
    (fun c y => A.mulVec y = c) (card_range_filter A)
    (fun c _ c' _ y hy hy' => hy.symm.trans hy')
    (fun c hc => hsolve c (mem_filter.1 hc).2)

/-- Transcripts of `T` tokens with `B` bits are in bijection with `Fin (2 ^ (B * T))`. -/
noncomputable def transcriptEquiv (B T : ℕ) : (Fin T → Fin (2 ^ B)) ≃ Fin (2 ^ (B * T)) :=
  Fintype.equivFinOfCardEq (cot_transcript_space_card B T)

/-- **Exact tightness of `B * T ≥ rank` for every system:** for every `𝔽₂` matrix `A` there is an
unrestricted adaptive CoT with `B = 1` bit and exactly `T = rank_𝔽₂ A` steps that solves every
consistent right-hand side (it writes the index of `c` in the column space; the decoder knows `A`).
Together with `xorsat_cot_rank_lower_bound`: the minimal transcript budget is *exactly* the rank. -/
theorem xorsat_cot_rank_exact {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2)) :
    ∃ P : AdaptiveCoT (Fin m → ZMod 2) (Fin n → ZMod 2) A.rank 1,
      ∀ c ∈ LinearMap.range A.mulVecLin, A.mulVec (P.answer c) = c := by
  classical
  set V := LinearMap.range A.mulVecLin with hV
  have hcard : Fintype.card {c // c ∈ V} = 2 ^ (1 * A.rank) := by
    rw [Fintype.card_subtype, hV, card_range_filter, one_mul]
  let e : {c // c ∈ V} ≃ Fin (2 ^ (1 * A.rank)) := Fintype.equivFinOfCardEq hcard
  let E := transcriptEquiv 1 A.rank
  let code : (Fin m → ZMod 2) → Fin A.rank → Fin (2 ^ 1) := fun c =>
    if h : c ∈ V then E.symm (e ⟨c, h⟩) else fun _ => ⟨0, by norm_num⟩
  let sol : (Fin m → ZMod 2) → (Fin n → ZMod 2) := fun c =>
    if h : c ∈ V then Classical.choose h else 0
  have hsol : ∀ c ∈ V, A.mulVec (sol c) = c := by
    intro c hc
    simp only [sol, dif_pos hc]
    have := Classical.choose_spec hc
    rwa [Matrix.mulVecLin_apply] at this
  let P : AdaptiveCoT (Fin m → ZMod 2) (Fin n → ZMod 2) A.rank 1 :=
    ⟨fun t c _ => if h : t < A.rank then code c ⟨t, h⟩ else ⟨0, by norm_num⟩,
      fun τ => sol (e.symm (E τ)).1⟩
  refine ⟨P, fun c hc => ?_⟩
  have htr : P.transcript c = code c := by
    funext t
    simp [P, AdaptiveCoT.transcript, AdaptiveCoT.token, t.isLt]
  have hans : P.answer c = sol c := by
    show sol (e.symm (E (P.transcript c))).1 = sol c
    rw [htr]
    simp only [code, dif_pos hc, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  rw [hans]
  exact hsol c hc

end CoTFootprint.XorsatLowerBound
