/-
Copyright (c) 2026 Seinari.
Authors: Talya Klinger
-/
import CoTFootprint.Footprint
import CoTFootprint.Reread

/-!
# Per-run privacy, masked running products and the exact covert length tax

`CoTFootprint.Footprint` proves the per-transcript (min-entropy) footprint law and its Shannon
form under a *tree-uniform* private-read hypothesis `PrivateRead`: at every node one fixed position
`i ∈ S \ Q` is avoided in **all** child subtrees (`∀ t, Avoids i (nx t)`), and (for parity) steps
with `S = ∅` are forbidden. The weaker definition is per run:

> each input-reading CoT step reads at least one input position that no other step of the same run reads.

This file proves the leakage bounds under that per-run hypothesis (`RunPrivate`),
with input-free filler steps (`S = ∅`) allowed uniformly, for parity (`Scheme`) and for general
alphabets (`GScheme`, coordinate-injective tasks incl. `S5`). The hierarchy

  `PrivateRead`  ⟹  `BranchPrivate` (per token branch)  ⟹  `RunPrivate` (per run)

holds. The last implication is strict (`runOnly_not_branchPrivate`: a correct 2-local parity
reader on 3 bits that is run-private but not branch-private). The tree-uniform bounds follow as corollaries.
The per-transcript bound needs only the run that produced the transcript to be
private (`GScheme.run_fiber_card_mul_le`).

**Proof idea.** Fix a run with private positions `i_1, …, i_T` (one per
input-reading step; they are distinct because each is read by only one step). If two inputs `z, z'`
give the same transcript and agree outside `{i_s}`, then changing `z` at `i_s` to `z' i_s` keeps
every token (only step `s` reads `i_s`, and its token is pinned by the transcript) and hence the
whole run and the answer; coordinate-injectivity forces `z i_s = z' i_s`. So a transcript class
injects into the assignments outside the private set: `|class| ≤ |Σ| ^ (N - T)`.

Also here:
* `runningProductMasked_mutualInfo`, `runningProductMasked_exact`: masked running product over any
  finite group with an injective mask from `r` seed bits leaks exactly
  `(⌈N/k⌉ - 1) · log |G| - r · log 2`; such a mask exists iff `2 ^ r ≤ |G| ^ (⌈N/k⌉ - 1)`.
  `runningProductMasked_mutualInfo_balanced`, `runningProductMasked_exact_zero`: with a balanced
  mask (exists iff `|G| ^ (⌈N/k⌉ - 1) ∣ 2 ^ r`) the leakage is exactly `0`. So
  `min I = max(0, (⌈N/k⌉ - 1) log₂ |G| - r)` bits is proved for every `r` when `|G|` is a power of
  `2`, and for `2 ^ r ≤ |G| ^ (⌈N/k⌉ - 1)` in general.
* `xorsat_covert_parity_tax_attained`, `xorsat_covert_parity_tax_exact`: the covert length tax
  `B · T ≥ rank A + ⌈N/k⌉ - 1` is attained (`B = 1`, `T = rank A + ⌈N/k⌉ - 1`), so it is an exact
  minimum (`IsLeast`); `xorsat_covert_parity_tax_run`, `xorsat_covert_parity_tax_seeded_run`: the lower
  bound holds for per-run private readers (also per seed). `xorsat_covert_parity_tax_reread`,
  `xorsat_covert_parity_tax_seeded`, `xorsat_covert_parity_tax_exact_all`: via `CoTFootprint.Reread` and integrality of `B · T`, the tax (with the
  ceiling) holds for **every** `k`-local reader, re-reading allowed, and is exact over all of them;
  `xorsat_covert_parity_tax_seeded` states it on every seed of a randomized reader (no `- r` loss
  in this worst-case, fixed-length, independent-input form, no private-read hypothesis).
* `Scheme.transcript_fiber_le_small`, `pr_transcript_le_small`, `mutualInfo_lower_bound_reread_small`: for re-reading
  readers the ceiling law `I ≥ ⌈N/k⌉ - 1 - r` (even per transcript) holds whenever `N ≤ 2k`, so
  the rounding question is open only for `N > 2k`, `k ∤ N`.
-/

open Finset
-- Keep the same typeclass parameters across each family of lemmas, including
-- the elementary cases whose proofs do not need all the instances.
set_option linter.unusedSectionVars false

open scoped Classical

namespace CoTFootprint

/-! ## 1. Per-run private reading, general alphabets -/

namespace GScheme

variable {N : ℕ} {Sig : Type} [Fintype Sig] [DecidableEq Sig] {Y Tok : Type}

/-- **Per-run private read.** On the run of `x`, every CoT step either
reads no input position (filler step) or reads some position `i` that no other step of this run
reads: not an earlier step (`i ∉ Q`, the positions read before on the run), not a later CoT step
and not the answer step (`i ∉ pathReads` of the rest of the run). -/
def RunPrivate : Finset (Fin N) → GScheme Sig N Tok Y → GInp Sig N → Prop
  | _, answer _ _, _ => True
  | Q, step S f nx, x => (S = ∅ ∨ ∃ i ∈ S, i ∉ Q ∧ i ∉ pathReads (nx (f x)) x) ∧
      RunPrivate (Q ∪ S) (nx (f x)) x

/-- **Per-token-branch private read.** At every node, for every token value `t`, the step either
reads nothing or reads a fresh position avoided in the whole subtree below `t` (the position may
depend on `t`). -/
def BranchPrivate : Finset (Fin N) → GScheme Sig N Tok Y → Prop
  | _, answer _ _ => True
  | Q, step S _ nx => (S = ∅ ∨ ∀ t, ∃ i ∈ S, i ∉ Q ∧ Avoids i (nx t)) ∧
      ∀ t, BranchPrivate (Q ∪ S) (nx t)

theorem PrivateRead.branchPrivate : ∀ {Q : Finset (Fin N)} {τ : GScheme Sig N Tok Y},
    PrivateRead Q τ → BranchPrivate Q τ
  | _, answer _ _, _ => trivial
  | _, step _ _ _nx, h =>
    ⟨h.1.elim Or.inl (fun ⟨i, hiS, hiQ, hav⟩ => Or.inr (fun t => ⟨i, hiS, hiQ, hav t⟩)),
      fun t => PrivateRead.branchPrivate (h.2 t)⟩

theorem BranchPrivate.runPrivate : ∀ {Q : Finset (Fin N)} {τ : GScheme Sig N Tok Y},
    BranchPrivate Q τ → ∀ x, RunPrivate Q τ x
  | _, answer _ _, _, _ => trivial
  | _, step _ f nx, h, x =>
    ⟨h.1.elim Or.inl (fun hb => by
        obtain ⟨i, hiS, hiQ, hav⟩ := hb (f x)
        exact Or.inr ⟨i, hiS, hiQ, avoids_not_mem_pathReads _ i hav x⟩),
      BranchPrivate.runPrivate (h.2 (f x)) x⟩

theorem PrivateRead.runPrivate {Q : Finset (Fin N)} {τ : GScheme Sig N Tok Y}
    (h : PrivateRead Q τ) (x : GInp Sig N) : RunPrivate Q τ x :=
  h.branchPrivate.runPrivate x

lemma transcript_step_eq {S : Finset (Fin N)} {f : GInp Sig N → Tok}
    {nx : Tok → GScheme Sig N Tok Y} {z x : GInp Sig N}
    (h : transcript (step S f nx) z = transcript (step S f nx) x) :
    f z = f x ∧ transcript (nx (f x)) z = transcript (nx (f x)) x := by
  rw [transcript_step, transcript_step, List.cons.injEq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  rw [h1] at h2; exact h2

/-- the positions read on a run are determined by the transcript -/
lemma pathReads_eq_of_transcript (τ : GScheme Sig N Tok Y) :
    ∀ x z : GInp Sig N, transcript τ z = transcript τ x → pathReads τ z = pathReads τ x := by
  induction τ with
  | answer S g => intro x z _; rfl
  | step S f nx ih =>
    intro x z h
    obtain ⟨h1, h2⟩ := transcript_step_eq h
    show S ∪ pathReads (nx (f z)) z = S ∪ pathReads (nx (f x)) x
    rw [h1, ih (f x) x z h2]

/-- **Separation lemma (per-run private read).** For a correct scheme on a `Q`-cylinder `A` and a
run of `x0` that is private, there is a set `P` of `infoSteps` positions (one private position per
input-reading step) such that two inputs of `A` with the transcript of `x0` that agree outside `P`
are equal. -/
theorem run_separation (τ : GScheme Sig N Tok Y) {k : ℕ} (hL : Local k τ)
    {F : GInp Sig N → Y} (hF : CoordInjective F) :
    ∀ (Q : Finset (Fin N)) (A : GInp Sig N → Prop),
      (∀ x, A x → ∀ i, i ∉ Q → ∀ a, A (Function.update x i a)) →
      (∀ x, A x → eval τ x = F x) →
      ∀ x0, A x0 → RunPrivate Q τ x0 →
      ∃ P : Finset (Fin N), P.card = infoSteps τ x0 ∧ Disjoint P Q ∧ P ⊆ pathReads τ x0 ∧
        ∀ z z', A z → A z' → transcript τ z = transcript τ x0 →
          transcript τ z' = transcript τ x0 → (∀ j, j ∉ P → z j = z' j) → z = z' := by
  induction τ with
  | answer S g =>
    intro Q A _ _ x0 _ _
    refine ⟨∅, by simp [infoSteps], by simp, by simp, ?_⟩
    intro z z' _ _ _ _ h; funext j; exact h j (by simp)
  | step S f nx ih =>
    intro Q A hcl hcorr x0 hx0 hP
    have hcl' : ∀ x, (A x ∧ f x = f x0) → ∀ i, i ∉ Q ∪ S → ∀ a,
        (A (Function.update x i a) ∧ f (Function.update x i a) = f x0) := by
      intro x hx i hi a
      simp only [mem_union, not_or] at hi
      exact ⟨hcl x hx.1 i hi.1 a, (hL.2.1.update_eq x hi.2 a).trans hx.2⟩
    have hcorr' : ∀ x, (A x ∧ f x = f x0) → eval (nx (f x0)) x = F x := by
      intro x hx; have := hcorr x hx.1; rw [eval_step, hx.2] at this; exact this
    obtain ⟨P', hcard, hdisj, hsub, hinj⟩ := ih (f x0) (hL.2.2 (f x0)) (Q ∪ S)
      (fun x => A x ∧ f x = f x0) hcl' hcorr' x0 ⟨hx0, rfl⟩ hP.2
    rcases hP.1 with hS | ⟨i, hiS, hiQ, hiR⟩
    · refine ⟨P', ?_, ?_, ?_, ?_⟩
      · show P'.card = (if S = ∅ then 0 else 1) + infoSteps (nx (f x0)) x0
        rw [if_pos hS, zero_add]; exact hcard
      · rw [hS, union_empty] at hdisj; exact hdisj
      · intro j hj; exact mem_union_right _ (hsub hj)
      · intro z z' hz hz' hzt hz't hagree
        obtain ⟨hz1, hz2⟩ := transcript_step_eq hzt
        obtain ⟨hz1', hz2'⟩ := transcript_step_eq hz't
        exact hinj z z' ⟨hz, hz1⟩ ⟨hz', hz1'⟩ hz2 hz2' hagree
    · have hiP' : i ∉ P' := fun h => hiR (hsub h)
      have hSne : S ≠ ∅ := ne_empty_of_mem hiS
      refine ⟨insert i P', ?_, ?_, ?_, ?_⟩
      · rw [card_insert_of_notMem hiP']
        show _ = (if S = ∅ then 0 else 1) + infoSteps (nx (f x0)) x0
        rw [if_neg hSne, hcard]; ring
      · rw [disjoint_insert_left]
        exact ⟨hiQ, disjoint_of_subset_right subset_union_left hdisj⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact mem_union_left _ hiS
        · exact mem_union_right _ (hsub hj)
      · intro z z' hz hz' hzt hz't hagree
        obtain ⟨hz1, hz2⟩ := transcript_step_eq hzt
        obtain ⟨hz1', hz2'⟩ := transcript_step_eq hz't
        have hiz : i ∉ pathReads (nx (f x0)) z := by
          rw [pathReads_eq_of_transcript (nx (f x0)) x0 z hz2]; exact hiR
        obtain ⟨w, hw⟩ : ∃ w, w = Function.update z i (z' i) := ⟨_, rfl⟩
        have hwA : A w := hw ▸ hcl z hz i hiQ (z' i)
        have hwf : f w = f x0 := by
          rw [← hz1']
          apply hL.2.1
          intro j hj
          by_cases hji : j = i
          · subst hji; simp [hw]
          · rw [hw, Function.update_of_ne hji]
            apply hagree j
            intro hjP
            rcases mem_insert.mp hjP with h | h
            · exact hji h
            · exact (disjoint_left.mp hdisj h) (mem_union_right _ hj)
        have hupd := update_unread (nx (f x0)) (hL.2.2 (f x0)) z i (z' i) hiz
        have hwt : transcript (nx (f x0)) w = transcript (nx (f x0)) x0 := by
          rw [hw, hupd.2]; exact hz2
        have hwz' : w = z' := hinj w z' ⟨hwA, hwf⟩ ⟨hz', hz1'⟩ hwt hz2' (by
          intro j hj
          by_cases hji : j = i
          · subst hji; simp [hw]
          · rw [hw, Function.update_of_ne hji]
            exact hagree j (fun h => by
              rcases mem_insert.mp h with h | h
              · exact hji h
              · exact hj h))
        have hzi : z i = z' i := by
          have e1 := hcorr z hz
          have e2 := hcorr z' hz'
          rw [eval_step, hz1] at e1
          rw [← hwz', eval_step, hwf, hw, hupd.1, e1] at e2
          apply hF z i
          rw [Function.update_eq_self]; exact e2
        rw [← hwz', hw, ← hzi, Function.update_eq_self]

/-- **Fibre law, per-run private read.** If the run of `x0` is private, its transcript class has at
most `|Σ| ^ (N - infoSteps)` inputs. -/
theorem run_fiber_card_mul_le (τ : GScheme Sig N Tok Y) {k : ℕ} (hL : Local k τ)
    {F : GInp Sig N → Y} (hF : CoordInjective F) (hC : ∀ x, eval τ x = F x) (x0 : GInp Sig N)
    (hP : RunPrivate ∅ τ x0) :
    (univ.filter (fun x => transcript τ x = transcript τ x0)).card *
      Fintype.card Sig ^ infoSteps τ x0 ≤ Fintype.card Sig ^ N := by
  obtain ⟨P, hcard, -, -, hinj⟩ := run_separation τ hL hF ∅ (fun _ => True)
    (fun _ _ _ _ _ => trivial) (fun x _ => hC x) x0 trivial hP
  have h1 : (univ.filter (fun x => transcript τ x = transcript τ x0)).card ≤
      (univ : Finset ({j : Fin N // j ∉ P} → Sig)).card := by
    apply card_le_card_of_injOn (fun z => fun j : {j : Fin N // j ∉ P} => z j.1)
      (fun _ _ => mem_univ _)
    intro z hz z' hz' hzz
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hz hz'
    exact hinj z z' trivial trivial hz hz' (fun j hj => congrFun hzz ⟨j, hj⟩)
  have hc : Fintype.card {j : Fin N // j ∉ P} = N - P.card := by
    rw [Fintype.card_subtype]
    have : (univ.filter (fun j : Fin N => j ∉ P)) = Pᶜ := by ext; simp
    rw [this, card_compl, Fintype.card_fin]
  rw [card_univ, Fintype.card_fun, hc] at h1
  have hPN : P.card ≤ N := by
    have := card_le_univ P; rwa [Fintype.card_fin] at this
  rw [← hcard]
  calc _ ≤ Fintype.card Sig ^ (N - P.card) * Fintype.card Sig ^ P.card :=
        Nat.mul_le_mul_right _ h1
    _ = Fintype.card Sig ^ N := by rw [← pow_add, Nat.sub_add_cancel hPN]

lemma ceil_sub_one_le_infoSteps [Nontrivial Sig] (τ : GScheme Sig N Tok Y) {k : ℕ} (hk : 0 < k)
    (hL : Local k τ) {F : GInp Sig N → Y} (hF : CoordInjective F) (hC : ∀ x, eval τ x = F x)
    (x0 : GInp Sig N) : (N + k - 1) / k - 1 ≤ infoSteps τ x0 := by
  have h := length_lower_bound τ hL hF hC x0
  have : (N + k - 1) / k ≤ infoSteps τ x0 + 1 := by
    rw [Nat.div_le_iff_le_mul_add_pred hk]
    exact le_trans (by omega : N + k - 1 ≤ N + (k - 1)) (by
      have := Nat.add_le_add_right h (k - 1); linarith [mul_comm k (infoSteps τ x0 + 1)])
  omega

/-- **Per-transcript law, general tasks, per-run private read.** If the run of `x0` is private, its
transcript has probability `≤ |Σ| ^ -(⌈N/k⌉ - 1)`. -/
theorem transcript_fiber_le_run [Nontrivial Sig] (τ : GScheme Sig N Tok Y) {k : ℕ} (hk : 0 < k)
    (hL : Local k τ) {F : GInp Sig N → Y} (hF : CoordInjective F) (hC : ∀ x, eval τ x = F x)
    (x0 : GInp Sig N) (hP : RunPrivate ∅ τ x0) :
    (univ.filter (fun x => transcript τ x = transcript τ x0)).card *
      Fintype.card Sig ^ ((N + k - 1) / k - 1) ≤ Fintype.card Sig ^ N :=
  le_trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right Fintype.card_pos (ceil_sub_one_le_infoSteps τ hk hL hF hC x0)))
    (run_fiber_card_mul_le τ hL hF hC x0 hP)

/-- **Covert length tax, counting form, per-run private read.** As `GScheme.covert_length_tax`,
with the private-read hypothesis weakened to: every run of every public instance is private. -/
theorem covert_length_tax_run [Nontrivial Sig] [Fintype Tok] {P Sol : Type} (Fam : Finset P)
    (τ : P → GScheme Sig N Tok Y) {k T : ℕ} (hk : 0 < k) (hL : ∀ a, Local k (τ a))
    (hP : ∀ a x, RunPrivate ∅ (τ a) x) {F : GInp Sig N → Y} (hF : CoordInjective F)
    (hC : ∀ a x, eval (τ a) x = F x) (ok : P → Sol → Prop) (dec : List Tok → Sol)
    (hdec : ∀ a ∈ Fam, ∀ x, ok a (dec (transcript (τ a) x)))
    (hdisj : ∀ a ∈ Fam, ∀ a' ∈ Fam, ∀ s, ok a s → ok a' s → a = a')
    (hT : ∀ a x, (transcript (τ a) x).length = T) :
    Fam.card * Fintype.card Sig ^ ((N + k - 1) / k - 1) ≤ Fintype.card Tok ^ T := by
  set M := (N + k - 1) / k - 1
  let Ps : P → Finset (List Tok) := fun a => univ.image (transcript (τ a))
  have hmany : ∀ a, Fintype.card Sig ^ M ≤ (Ps a).card := by
    intro a
    have hsum : (univ : Finset (GInp Sig N)).card =
        ∑ π ∈ Ps a, (univ.filter (fun x => transcript (τ a) x = π)).card :=
      card_eq_sum_card_image _ _
    have hb : ∀ π ∈ Ps a, (univ.filter (fun x => transcript (τ a) x = π)).card *
        Fintype.card Sig ^ M ≤ Fintype.card Sig ^ N := by
      intro π hπ
      obtain ⟨x0, -, rfl⟩ := mem_image.mp hπ
      exact transcript_fiber_le_run (τ a) hk (hL a) hF (hC a) x0 (hP a x0)
    have h1 : Fintype.card Sig ^ N * Fintype.card Sig ^ M ≤ (Ps a).card * Fintype.card Sig ^ N := by
      rw [card_univ, Fintype.card_fun, Fintype.card_fin] at hsum
      calc Fintype.card Sig ^ N * Fintype.card Sig ^ M
          = ∑ π ∈ Ps a, (univ.filter (fun x => transcript (τ a) x = π)).card *
              Fintype.card Sig ^ M := by rw [hsum, Finset.sum_mul]
        _ ≤ ∑ _π ∈ Ps a, Fintype.card Sig ^ N := Finset.sum_le_sum hb
        _ = (Ps a).card * Fintype.card Sig ^ N := by rw [Finset.sum_const, smul_eq_mul]
    have hpos : 0 < Fintype.card Sig ^ N := pow_pos Fintype.card_pos _
    nlinarith
  have hdisjoint : (Fam : Set P).PairwiseDisjoint Ps := by
    intro a ha a' ha' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro π h1 h2
    obtain ⟨x, -, rfl⟩ := mem_image.mp h1
    obtain ⟨x', -, hx'⟩ := mem_image.mp h2
    exact hne (hdisj a ha a' ha' _ (hdec a ha x) (hx' ▸ hdec a' ha' x'))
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

/-- the `S5` per-transcript law for per-run private readers -/
theorem s5_transcript_fiber_le_run {N : ℕ} {Tok : Type}
    (τ : GScheme (Equiv.Perm (Fin 5)) N Tok (Equiv.Perm (Fin 5)))
    {k : ℕ} (hk : 0 < k) (hL : GScheme.Local k τ)
    (hC : ∀ x, GScheme.eval τ x = (List.ofFn x).prod) (x0 : GInp (Equiv.Perm (Fin 5)) N)
    (hP : GScheme.RunPrivate ∅ τ x0) :
    (univ.filter (fun x => GScheme.transcript τ x = GScheme.transcript τ x0)).card *
      120 ^ ((N + k - 1) / k - 1) ≤ 120 ^ N := by
  have h := GScheme.transcript_fiber_le_run τ hk hL groupProd_coordInjective hC x0 hP
  have hc : Fintype.card (Equiv.Perm (Fin 5)) = 120 := by
    rw [Fintype.card_perm, Fintype.card_fin]; rfl
  rwa [hc] at h

/-- parity over `ZMod 2` is coordinate-injective -/
theorem parity_coordInjective {N : ℕ} : CoordInjective (fun x : GInp (ZMod 2) N => ∑ i, x i) := by
  intro x i a b h
  dsimp only at h
  rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ (mem_univ i)] at h
  simp only [Function.update_self] at h
  have e : ∀ c : ZMod 2, ∑ j ∈ univ.erase i, Function.update x i c j = ∑ j ∈ univ.erase i, x j :=
    fun c => Finset.sum_congr rfl (fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _)
  rw [e, e] at h
  exact add_right_cancel h

section GeneralTax

variable {N : ℕ} {Sig : Type} [Fintype Sig] [DecidableEq Sig] {Y : Type}

/-- **Covert length tax over the public rank bound, per-run private read.** -/
theorem xorsat_covert_length_tax_run {m n B T k : ℕ} [Nontrivial Sig]
    (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (τ : (Fin m → ZMod 2) → GScheme Sig N (Fin (2 ^ B)) Y) (hk : 0 < k)
    (hL : ∀ c, GScheme.Local k (τ c)) (hP : ∀ c x, GScheme.RunPrivate ∅ (τ c) x)
    {F : GInp Sig N → Y} (hF : CoordInjective F) (hC : ∀ c x, GScheme.eval (τ c) x = F x)
    (dec : List (Fin (2 ^ B)) → (Fin n → ZMod 2))
    (hdec : ∀ c ∈ LinearMap.range A.mulVecLin, ∀ x, A.mulVec (dec (GScheme.transcript (τ c) x)) = c)
    (hT : ∀ c x, (GScheme.transcript (τ c) x).length = T) :
    2 ^ A.rank * Fintype.card Sig ^ ((N + k - 1) / k - 1) ≤ 2 ^ (B * T) := by
  have h := GScheme.covert_length_tax_run (univ.filter (· ∈ LinearMap.range A.mulVecLin)) τ hk hL
    hP hF hC (fun c y => A.mulVec y = c) dec (fun c hc x => hdec c (mem_filter.mp hc).2 x)
    (fun c _ c' _ y hy hy' => hy.symm.trans hy') hT
  rwa [CoTFootprint.XorsatLowerBound.card_range_filter, Fintype.card_fin, ← pow_mul] at h

/-- **Covert parity tax, per-run private read:** `rank A + ⌈N/k⌉ - 1 ≤ B · T`. -/
theorem xorsat_covert_parity_tax_run {m n B T k : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (τ : (Fin m → ZMod 2) → GScheme (ZMod 2) N (Fin (2 ^ B)) (ZMod 2)) (hk : 0 < k)
    (hL : ∀ c, GScheme.Local k (τ c)) (hP : ∀ c x, GScheme.RunPrivate ∅ (τ c) x)
    (hC : ∀ c x, GScheme.eval (τ c) x = ∑ i, x i)
    (dec : List (Fin (2 ^ B)) → (Fin n → ZMod 2))
    (hdec : ∀ c ∈ LinearMap.range A.mulVecLin, ∀ x, A.mulVec (dec (GScheme.transcript (τ c) x)) = c)
    (hT : ∀ c x, (GScheme.transcript (τ c) x).length = T) :
    A.rank + ((N + k - 1) / k - 1) ≤ B * T := by
  have h := xorsat_covert_length_tax_run A τ hk hL hP parity_coordInjective hC dec hdec hT
  rw [ZMod.card, ← pow_add] at h
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h

/-- **Covert parity tax for randomized readers (every seed), per-run private read.** The
private-read version (hypothesis `RunPrivate`); the unconditional all-readers version is
`xorsat_covert_parity_tax_seeded` (in `section TaxReread`, proved from
`xorsat_covert_parity_tax_reread`). A reader with an `r`-bit private seed `ρ` (read sets,
tokens, answer and even the public decoder may depend on `ρ`; the transcript length `T ρ` is
fixed per seed) pays the full tax on every seed: `rank A + ⌈N/k⌉ - 1 ≤ B · T ρ`. -/
theorem xorsat_covert_parity_tax_seeded_run {m n B k r : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (τ : (Fin r → ZMod 2) → (Fin m → ZMod 2) → GScheme (ZMod 2) N (Fin (2 ^ B)) (ZMod 2))
    (hk : 0 < k) (hL : ∀ ρ c, GScheme.Local k (τ ρ c))
    (hP : ∀ ρ c x, GScheme.RunPrivate ∅ (τ ρ c) x)
    (hC : ∀ ρ c x, GScheme.eval (τ ρ c) x = ∑ i, x i)
    (dec : (Fin r → ZMod 2) → List (Fin (2 ^ B)) → (Fin n → ZMod 2))
    (hdec : ∀ ρ, ∀ c ∈ LinearMap.range A.mulVecLin, ∀ x,
      A.mulVec (dec ρ (GScheme.transcript (τ ρ c) x)) = c)
    (T : (Fin r → ZMod 2) → ℕ) (hT : ∀ ρ c x, (GScheme.transcript (τ ρ c) x).length = T ρ)
    (ρ : Fin r → ZMod 2) :
    A.rank + ((N + k - 1) / k - 1) ≤ B * T ρ :=
  xorsat_covert_parity_tax_run A (τ ρ) hk (hL ρ) (hP ρ) (hC ρ) (dec ρ) (hdec ρ) (hT ρ)

end GeneralTax

/-! ## 2. Shannon form with a private seed, per-run private read -/

section GeneralEntropyRun

open CoTFootprint.FiniteEntropy Real

variable {N : ℕ} {Sig : Type} [Fintype Sig] [DecidableEq Sig] {Y Tok : Type} [Fintype Tok]
  [Nonempty Sig]

/-- **Transcript entropy, per-run private read.** With `r` seed bits, `H(C) ≥ (⌈N/k⌉ - 1) log |Σ|`
(indeed every transcript has probability `≤ |Σ| ^ -(⌈N/k⌉ - 1)`). -/
theorem GScheme.H_transcript_lower_run [Nontrivial Sig] {k r D : ℕ} (hk : 0 < k)
    (τ : (Fin r → ZMod 2) → GScheme Sig N Tok Y) (hL : ∀ ρ, GScheme.Local k (τ ρ))
    (hP : ∀ ρ x, GScheme.RunPrivate ∅ (τ ρ) x) {F : GInp Sig N → Y} (hF : CoordInjective F)
    (hC : ∀ ρ x, GScheme.eval (τ ρ) x = F x)
    (hD : ∀ ρ x, (GScheme.transcript (τ ρ) x).length ≤ D) :
    ((N + k - 1) / k - 1 : ℕ) * Real.log (Fintype.card Sig) ≤
      H (gunif Sig N r) (fun ω : GOmega Sig N r => pad D (GScheme.transcript (τ ω.2) ω.1)) := by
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
        (GScheme.transcript_fiber_le_run (τ ρ) hk (hL ρ) hF (hC ρ) x0 (hP ρ x0))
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
  have := H_ge_of_pr_le (gunif Sig N r) C (q := 1 / (q : ℝ) ^ M) (by positivity)
    (fun ω _ => hprC ω)
  rwa [one_div, Real.log_inv, neg_neg, Real.log_pow] at this

/-- **Randomized footprint law, general tasks (incl. `S5`), per-run private read.**
`I[X; C] ≥ (⌈N/k⌉ - 1) · log |Σ| - r · log 2`. -/
theorem GScheme.mutualInfo_lower_bound_run [Nontrivial Sig] {k r D : ℕ} (hk : 0 < k)
    (τ : (Fin r → ZMod 2) → GScheme Sig N Tok Y) (hL : ∀ ρ, GScheme.Local k (τ ρ))
    (hP : ∀ ρ x, GScheme.RunPrivate ∅ (τ ρ) x) {F : GInp Sig N → Y} (hF : CoordInjective F)
    (hC : ∀ ρ x, GScheme.eval (τ ρ) x = F x)
    (hD : ∀ ρ x, (GScheme.transcript (τ ρ) x).length ≤ D) :
    ((N + k - 1) / k - 1 : ℕ) * Real.log (Fintype.card Sig) - r * Real.log 2 ≤
      mi (gunif Sig N r) (fun ω : GOmega Sig N r => ω.1)
        (fun ω : GOmega Sig N r => pad D (GScheme.transcript (τ ω.2) ω.1)) := by
  have hHC := GScheme.H_transcript_lower_run hk τ hL hP hF hC hD
  have hHXC : H (gunif Sig N r) (fun ω => ((ω.1 : GInp Sig N),
      pad D (GScheme.transcript (τ ω.2) ω.1))) ≤
      N * Real.log (Fintype.card Sig) + r * Real.log 2 := by
    rw [← H_gunif_id r]; exact H_le_H_id _ _
  have hHX := H_gX (Sig := Sig) (N := N) r
  unfold mi
  rw [hHX]
  linarith

/-- **`S5` state tracking, Shannon form, per-run private read.** -/
theorem s5_mutualInfo_lower_bound_run {k r D : ℕ} (hk : 0 < k)
    (τ : (Fin r → ZMod 2) → GScheme (Equiv.Perm (Fin 5)) N Tok (Equiv.Perm (Fin 5)))
    (hL : ∀ ρ, GScheme.Local k (τ ρ)) (hP : ∀ ρ x, GScheme.RunPrivate ∅ (τ ρ) x)
    (hC : ∀ ρ x, GScheme.eval (τ ρ) x = (List.ofFn x).prod)
    (hD : ∀ ρ x, (GScheme.transcript (τ ρ) x).length ≤ D) :
    ((N + k - 1) / k - 1 : ℕ) * Real.log 120 - r * Real.log 2 ≤
      mi (gunif (Equiv.Perm (Fin 5)) N r) (fun ω => ω.1)
        (fun ω => pad D (GScheme.transcript (τ ω.2) ω.1)) := by
  have h := GScheme.mutualInfo_lower_bound_run hk τ hL hP groupProd_coordInjective hC hD
  have hc : (Fintype.card (Equiv.Perm (Fin 5)) : ℝ) = 120 := by
    rw [Fintype.card_perm, Fintype.card_fin]; norm_num [Nat.factorial]
  rwa [hc] at h

/-- the tree-uniform general-alphabet law is a corollary -/
theorem GScheme.mutualInfo_lower_bound_of_privateRead [Nontrivial Sig] {k r D : ℕ} (hk : 0 < k)
    (τ : (Fin r → ZMod 2) → GScheme Sig N Tok Y) (hL : ∀ ρ, GScheme.Local k (τ ρ))
    (hP : ∀ ρ, GScheme.PrivateRead ∅ (τ ρ)) {F : GInp Sig N → Y} (hF : CoordInjective F)
    (hC : ∀ ρ x, GScheme.eval (τ ρ) x = F x)
    (hD : ∀ ρ x, (GScheme.transcript (τ ρ) x).length ≤ D) :
    ((N + k - 1) / k - 1 : ℕ) * Real.log (Fintype.card Sig) - r * Real.log 2 ≤
      mi (gunif Sig N r) (fun ω : GOmega Sig N r => ω.1)
        (fun ω : GOmega Sig N r => pad D (GScheme.transcript (τ ω.2) ω.1)) :=
  GScheme.mutualInfo_lower_bound_run hk τ hL (fun ρ x => (hP ρ).runPrivate x) hF hC hD

end GeneralEntropyRun

/-! ## 3. Parity (`Scheme`): per-run private read, filler steps allowed -/

namespace Scheme

variable {N : ℕ} {Tok : Type}

/-- **Per-run private read for parity schemes** (filler steps `S = ∅` allowed). -/
def RunPrivate : Finset (Fin N) → Scheme N Tok → Inp N → Prop
  | _, answer _ _, _ => True
  | Q, step S f nx, x => (S = ∅ ∨ ∃ i ∈ S, i ∉ Q ∧ i ∉ pathReads (nx (f x)) x) ∧
      RunPrivate (Q ∪ S) (nx (f x)) x

/-- **Per-token-branch private read for parity schemes** (filler steps allowed). -/
def BranchPrivate : Finset (Fin N) → Scheme N Tok → Prop
  | _, answer _ _ => True
  | Q, step S _ nx => (S = ∅ ∨ ∀ t, ∃ i ∈ S, i ∉ Q ∧ Avoids i (nx t)) ∧
      ∀ t, BranchPrivate (Q ∪ S) (nx t)

theorem PrivateRead.branchPrivate : ∀ {Q : Finset (Fin N)} {τ : Scheme N Tok},
    PrivateRead Q τ → BranchPrivate Q τ
  | _, answer _ _, _ => trivial
  | _, step _ _ nx, h =>
    ⟨Or.inr (fun t => by obtain ⟨i, hiS, hiQ, hav⟩ := h.1; exact ⟨i, hiS, hiQ, hav t⟩),
      fun t => PrivateRead.branchPrivate (h.2 t)⟩

theorem BranchPrivate.runPrivate : ∀ {Q : Finset (Fin N)} {τ : Scheme N Tok},
    BranchPrivate Q τ → ∀ x, RunPrivate Q τ x
  | _, answer _ _, _, _ => trivial
  | _, step _ f nx, h, x =>
    ⟨h.1.elim Or.inl (fun hb => by
        obtain ⟨i, hiS, hiQ, hav⟩ := hb (f x)
        exact Or.inr ⟨i, hiS, hiQ, avoids_not_mem_pathReads _ i hav x⟩),
      BranchPrivate.runPrivate (h.2 (f x)) x⟩

theorem PrivateRead.runPrivate {Q : Finset (Fin N)} {τ : Scheme N Tok}
    (h : PrivateRead Q τ) (x : Inp N) : RunPrivate Q τ x :=
  h.branchPrivate.runPrivate x

/-- a parity scheme as a general-alphabet scheme -/
def toG : Scheme N Tok → GScheme (ZMod 2) N Tok (ZMod 2)
  | answer S g => GScheme.answer S g
  | step S f nx => GScheme.step S f (fun t => toG (nx t))

lemma eval_toG : ∀ (τ : Scheme N Tok) (x : Inp N), GScheme.eval τ.toG x = eval τ x
  | answer _ _, _ => rfl
  | step _ f nx, x => eval_toG (nx (f x)) x

lemma transcript_toG : ∀ (τ : Scheme N Tok) (x : Inp N),
    GScheme.transcript τ.toG x = transcript τ x
  | answer _ _, _ => rfl
  | step _ f nx, x => by
    show f x :: GScheme.transcript (nx (f x)).toG x = f x :: transcript (nx (f x)) x
    rw [transcript_toG (nx (f x)) x]

lemma pathReads_toG : ∀ (τ : Scheme N Tok) (x : Inp N), GScheme.pathReads τ.toG x = pathReads τ x
  | answer _ _, _ => rfl
  | step S f nx, x => by
    show S ∪ GScheme.pathReads (nx (f x)).toG x = S ∪ pathReads (nx (f x)) x
    rw [pathReads_toG (nx (f x)) x]

lemma local_toG {k : ℕ} : ∀ {τ : Scheme N Tok}, Local k τ → GScheme.Local k τ.toG
  | answer _ _, h => h
  | step _ _ _nx, h => ⟨h.1, h.2.1, fun t => local_toG (h.2.2 t)⟩

lemma avoids_toG {i : Fin N} : ∀ {τ : Scheme N Tok}, Avoids i τ → GScheme.Avoids i τ.toG
  | answer _ _, h => h
  | step _ _ _nx, h => ⟨h.1, fun t => avoids_toG (h.2 t)⟩

lemma runPrivate_toG : ∀ {Q : Finset (Fin N)} {τ : Scheme N Tok} {x : Inp N},
    RunPrivate Q τ x → GScheme.RunPrivate Q τ.toG x
  | _, answer _ _, _, _ => trivial
  | _, step S f nx, x, h => by
    refine ⟨?_, runPrivate_toG h.2⟩
    rcases h.1 with h1 | ⟨i, hiS, hiQ, hi⟩
    · exact Or.inl h1
    · refine Or.inr ⟨i, hiS, hiQ, ?_⟩
      show i ∉ GScheme.pathReads (nx (f x)).toG x
      rw [pathReads_toG]; exact hi

lemma privateRead_toG : ∀ {Q : Finset (Fin N)} {τ : Scheme N Tok},
    PrivateRead Q τ → GScheme.PrivateRead Q τ.toG
  | _, answer _ _, _ => trivial
  | _, step _ _ nx, h => by
    obtain ⟨⟨i, hiS, hiQ, hav⟩, h2⟩ := h
    exact ⟨Or.inr ⟨i, hiS, hiQ, fun t => avoids_toG (hav t)⟩, fun t => privateRead_toG (h2 t)⟩

/-- **Per-transcript law, parity, per-run private read.** If the run producing `π` is private
(filler steps allowed), then `#{x : C(x) = π} · 2 ^ (⌈N/k⌉ - 1) ≤ 2 ^ N`. -/
theorem transcript_fiber_le_run (τ : Scheme N Tok) {k : ℕ} (hk : 0 < k) (hL : Local k τ)
    (hC : Computes τ) (π : List Tok) (hP : ∀ x, transcript τ x = π → RunPrivate ∅ τ x) :
    (univ.filter (fun x => transcript τ x = π)).card * 2 ^ ((N + k - 1) / k - 1) ≤ 2 ^ N := by
  rcases (univ.filter (fun x : Inp N => transcript τ x = π)).eq_empty_or_nonempty with h | ⟨x0, hx0⟩
  · simp [h]
  · have hx0' := (mem_filter.mp hx0).2
    have h := GScheme.transcript_fiber_le_run τ.toG hk (local_toG hL) parity_coordInjective
      (fun x => by rw [eval_toG]; exact hC x) x0 (runPrivate_toG (hP x0 hx0'))
    have he : (univ.filter (fun x : Inp N => transcript τ x = π)) =
        (univ.filter (fun x : GInp (ZMod 2) N =>
          GScheme.transcript τ.toG x = GScheme.transcript τ.toG x0)) := by
      ext x; simp only [mem_filter, mem_univ, true_and, transcript_toG, hx0']
    rw [he]
    rwa [ZMod.card] at h

end Scheme

section ParityEntropyRun

open CoTFootprint.FiniteEntropy Real

variable {N : ℕ} {Tok : Type} [Fintype Tok]

/-- **Seeded per-transcript bound from a per-seed fibre bound.** If, for every seed, every
transcript class has at most `2 ^ N / 2 ^ M` inputs, then every transcript has probability
`≤ 2 ^ -M` under uniform `(X, R)`. -/
theorem pr_transcript_le_of_fiber {r D M : ℕ} (τ : (Fin r → ZMod 2) → Scheme N Tok)
    (hD : ∀ ρ x, (Scheme.transcript (τ ρ) x).length ≤ D)
    (hfib0 : ∀ ρ l, (univ.filter (fun x => Scheme.transcript (τ ρ) x = l)).card * 2 ^ M ≤ 2 ^ N)
    (ω : Omega N r) :
    pr (unif N r) (fun ω : Omega N r => pad D (Scheme.transcript (τ ω.2) ω.1))
      (pad D (Scheme.transcript (τ ω.2) ω.1)) ≤ 1 / 2 ^ M := by
  set C := fun ω : Omega N r => pad D (Scheme.transcript (τ ω.2) ω.1)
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
      exact le_trans (Nat.mul_le_mul_right _ (card_le_card hsub)) (hfib0 ρ _)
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
  exact hprC ω

/-- **Shannon form from a per-seed fibre bound.** If, for every seed, every transcript class has at
most `2 ^ N / 2 ^ M` inputs, then `I[X; C] ≥ (M - r) · log 2`. -/
theorem mutualInfo_lower_of_fiber {r D M : ℕ} (τ : (Fin r → ZMod 2) → Scheme N Tok)
    (hD : ∀ ρ x, (Scheme.transcript (τ ρ) x).length ≤ D)
    (hfib0 : ∀ ρ l, (univ.filter (fun x => Scheme.transcript (τ ρ) x = l)).card * 2 ^ M ≤ 2 ^ N) :
    ((M : ℝ) - r) * Real.log 2 ≤
      mi (unif N r) (fun ω : Omega N r => ω.1)
        (fun ω : Omega N r => pad D (Scheme.transcript (τ ω.2) ω.1)) := by
  set C := fun ω : Omega N r => pad D (Scheme.transcript (τ ω.2) ω.1)
  have hprC := pr_transcript_le_of_fiber τ hD hfib0
  have hHC : (M : ℝ) * Real.log 2 ≤ H (unif N r) C := by
    have := H_ge_of_pr_le (unif N r) C (q := 1 / 2 ^ M) (by positivity) (fun ω _ => hprC ω)
    rwa [one_div, Real.log_inv, neg_neg, Real.log_pow] at this
  have hHXC : H (unif N r) (fun ω => ((ω.1 : Inp N), C ω)) ≤ (N + r) * Real.log 2 := by
    rw [← H_unif_id r]; exact H_le_H_id _ _
  have hHX := H_X (N := N) r
  unfold mi
  rw [hHX]
  nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]

/-- **Randomized footprint law (parity), per-run private read.** With a uniform private seed of
`r` bits and any token alphabet, if every seeded scheme is `k`-local and correct and every run is
private in the per-run sense (each input-reading CoT step reads a position no other step of the same
run reads; filler steps allowed), then `I[X; C] ≥ (⌈N/k⌉ - 1 - r) · log 2`. -/
theorem mutualInfo_lower_bound_run {k r D : ℕ} (hk : 0 < k) (τ : (Fin r → ZMod 2) → Scheme N Tok)
    (hL : ∀ ρ, Scheme.Local k (τ ρ)) (hP : ∀ ρ x, Scheme.RunPrivate ∅ (τ ρ) x)
    (hC : ∀ ρ, Scheme.Computes (τ ρ)) (hD : ∀ ρ x, (Scheme.transcript (τ ρ) x).length ≤ D) :
    (((N + k - 1) / k - 1 : ℕ) - (r : ℝ)) * Real.log 2 ≤
      mi (unif N r) (fun ω : Omega N r => ω.1)
        (fun ω : Omega N r => pad D (Scheme.transcript (τ ω.2) ω.1)) :=
  mutualInfo_lower_of_fiber τ hD (fun ρ l =>
    Scheme.transcript_fiber_le_run (τ ρ) hk (hL ρ) (hC ρ) l (fun x _ => hP ρ x))

/-- **Seeded per-transcript (min-entropy) law, parity, per-run private read.** Under uniform
`(X, R)`, every transcript has probability `≤ 2 ^ -(⌈N/k⌉ - 1)`. -/
theorem pr_transcript_le_run {k r D : ℕ} (hk : 0 < k) (τ : (Fin r → ZMod 2) → Scheme N Tok)
    (hL : ∀ ρ, Scheme.Local k (τ ρ)) (hP : ∀ ρ x, Scheme.RunPrivate ∅ (τ ρ) x)
    (hC : ∀ ρ, Scheme.Computes (τ ρ)) (hD : ∀ ρ x, (Scheme.transcript (τ ρ) x).length ≤ D)
    (ω : Omega N r) :
    pr (unif N r) (fun ω : Omega N r => pad D (Scheme.transcript (τ ω.2) ω.1))
      (pad D (Scheme.transcript (τ ω.2) ω.1)) ≤ 1 / 2 ^ ((N + k - 1) / k - 1) :=
  pr_transcript_le_of_fiber τ hD (fun ρ l =>
    Scheme.transcript_fiber_le_run (τ ρ) hk (hL ρ) (hC ρ) l (fun x _ => hP ρ x)) ω

/-- the tree-uniform statement `mutualInfo_lower_bound` is a corollary -/
theorem mutualInfo_lower_bound_of_privateRead {k r D : ℕ} (hk : 0 < k)
    (τ : (Fin r → ZMod 2) → Scheme N Tok)
    (hL : ∀ ρ, Scheme.Local k (τ ρ)) (hP : ∀ ρ, Scheme.PrivateRead ∅ (τ ρ))
    (hC : ∀ ρ, Scheme.Computes (τ ρ)) (hD : ∀ ρ x, (Scheme.transcript (τ ρ) x).length ≤ D) :
    (((N + k - 1) / k - 1 : ℕ) - (r : ℝ)) * Real.log 2 ≤
      mi (unif N r) (fun ω : Omega N r => ω.1)
        (fun ω : Omega N r => pad D (Scheme.transcript (τ ω.2) ω.1)) :=
  mutualInfo_lower_bound_run hk τ hL (fun ρ x => (hP ρ).runPrivate x) hC hD

/-- **Exactness under the weakest hypothesis.** For `N, k ≥ 1`, any `r`, any `D ≥ ⌈N/k⌉ - 1`: the
minimum of `I[X; C]` over all correct `k`-local readers whose runs are private (per-run, filler
steps allowed) is exactly `max(0, ⌈N/k⌉ - 1 - r)` bits, attained by masked running parity. -/
theorem runPrivate_leakage_exact {k r D : ℕ} (hk : 0 < k) (hN : 0 < N)
    (hD : (N + k - 1) / k - 1 ≤ D) :
    (∀ (Tok : Type) [Fintype Tok] (τ : (Fin r → ZMod 2) → Scheme N Tok),
      (∀ ρ, Scheme.Local k (τ ρ)) → (∀ ρ x, Scheme.RunPrivate ∅ (τ ρ) x) →
      (∀ ρ, Scheme.Computes (τ ρ)) → (∀ ρ x, (Scheme.transcript (τ ρ) x).length ≤ D) →
      (((N + k - 1) / k - 1 : ℕ) - (min r ((N + k - 1) / k - 1) : ℕ) : ℝ) * Real.log 2 ≤
        mi (unif N r) (fun ω : Omega N r => ω.1)
          (fun ω : Omega N r => pad D (Scheme.transcript (τ ω.2) ω.1))) ∧
    (∀ ρ x, Scheme.RunPrivate ∅ (runningParity (N := N) k r ρ) x) ∧
    mi (unif N r) (fun ω : Omega N r => ω.1) (rpC (N := N) (k := k) (r := r) D) =
      (((N + k - 1) / k - 1 : ℕ) - (min r ((N + k - 1) / k - 1) : ℕ) : ℝ) * Real.log 2 := by
  refine ⟨?_, fun ρ x => ((runningParity_spec hk hN ρ).2.1).runPrivate x,
    runningParity_mutualInfo hk hN D hD⟩
  intro Tok _ τ hL hP hC hlen
  have h1 := mutualInfo_lower_bound_run hk τ hL hP hC hlen
  have h0 : 0 ≤ mi (unif N r) (fun ω : Omega N r => ω.1)
      (fun ω : Omega N r => pad D (Scheme.transcript (τ ω.2) ω.1)) := mi_nonneg _ _ _
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases le_total r ((N + k - 1) / k - 1) with h | h
  · rw [min_eq_left h]; exact h1
  · rw [min_eq_right h]; simp only [sub_self, zero_mul]; exact h0

end ParityEntropyRun

/-! ## 4. The hierarchy is strict: run-private but not branch-private

`N = 3`, `k = 2`. Step 1 reads `{0, 1}` and emits `t = x₀ + x₁`; step 2 reads `{2}` and emits
`u = x₂`; the answer step re-reads position `0` if `u = 0` and position `1` if `u = 1`, and outputs
`t + u`. Every run is private (step 1's private position is `1` or `0` depending on the *later*
token `u`), but no single position of step 1 is avoided in the whole subtree below `t`. -/

section Strict

/-- the run-private, not branch-private, reader -/
def runOnlyScheme : Scheme 3 (ZMod 2) :=
  .step {0, 1} (fun x => x 0 + x 1) (fun t =>
    .step {2} (fun x => x 2) (fun u =>
      if u = 0 then .answer {0} (fun _ => t + u) else .answer {1} (fun _ => t + u)))

lemma runOnlyScheme_eval_vec : ∀ a b c : ZMod 2,
    Scheme.eval runOnlyScheme ![a, b, c] = a + b + c := by decide

lemma runOnlyScheme_computes : Scheme.Computes runOnlyScheme := by
  intro x
  have hx : x = ![x 0, x 1, x 2] := by funext i; fin_cases i <;> rfl
  rw [hx, runOnlyScheme_eval_vec]
  unfold parity
  rw [Fin.sum_univ_three]; rfl

lemma runOnlyScheme_local : Scheme.Local 2 runOnlyScheme := by
  refine ⟨by decide, ?_, fun t => ⟨by decide, ?_, fun u => ?_⟩⟩
  · intro x y h; simp only; rw [h 0 (by simp), h 1 (by simp)]
  · intro x y h; exact h 2 (by simp)
  · dsimp only
    by_cases hu : u = 0
    · rw [if_pos hu]; exact ⟨by decide, fun _ _ _ => rfl⟩
    · rw [if_neg hu]; exact ⟨by decide, fun _ _ _ => rfl⟩

lemma runOnlyScheme_runPrivate (x : Inp 3) : Scheme.RunPrivate ∅ runOnlyScheme x := by
  refine ⟨Or.inr ?_, Or.inr ⟨2, by simp, by decide, ?_⟩, ?_⟩
  · by_cases h : x 2 = 0
    · refine ⟨1, by simp, by simp, ?_⟩
      simp [Scheme.pathReads, h]
    · refine ⟨0, by simp, by simp, ?_⟩
      simp [Scheme.pathReads, h]
  · by_cases h : x 2 = 0
    · simp [Scheme.pathReads, h]
    · simp [Scheme.pathReads, h]
  · by_cases h : x 2 = 0
    · simp [Scheme.RunPrivate, h]
    · simp [Scheme.RunPrivate, h]

lemma runOnlyScheme_not_branchPrivate : ¬ Scheme.BranchPrivate ∅ runOnlyScheme := by
  intro hB
  rcases hB.1 with h | h
  · exact absurd h (by decide)
  · obtain ⟨i, hi, -, hav⟩ := h 0
    have h0 := hav.2 0
    have h1 := hav.2 1
    dsimp only at h0 h1
    rw [if_neg (by decide)] at h1
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact h0 (by simp)
    · exact h1 (by simp)

/-- **Strictness.** A correct `2`-local parity reader whose every run is private
but which is neither branch-private nor tree-uniform private-read. The per-run theorems
(`transcript_fiber_le_run`, `mutualInfo_lower_bound_run`) apply to it; the tree-uniform ones do not. -/
theorem runOnly_not_branchPrivate :
    Scheme.Local 2 runOnlyScheme ∧ Scheme.Computes runOnlyScheme ∧
      (∀ x, Scheme.RunPrivate ∅ runOnlyScheme x) ∧ ¬ Scheme.BranchPrivate ∅ runOnlyScheme ∧
      ¬ Scheme.PrivateRead ∅ runOnlyScheme :=
  ⟨runOnlyScheme_local, runOnlyScheme_computes, runOnlyScheme_runPrivate,
    runOnlyScheme_not_branchPrivate, fun h => runOnlyScheme_not_branchPrivate h.branchPrivate⟩

end Strict

/-! ## 5. Masked running product: exactness for `r > 0` over any finite group -/

section RunningProductMasked

open CoTFootprint.FiniteEntropy Real

variable {N : ℕ} {G : Type} [Group G] [Fintype G] [DecidableEq G] (k : ℕ)

/-- masked running product: step `j` emits `(prefix product through chunk j) · μ j`; the next step
removes the mask (it knows the seed). -/
def rpgm (μ : ℕ → G) : ℕ → ℕ → G → GScheme G N G G
  | 0, j, acc => .answer (chunk k j) (fun x => acc * gcprod k j x)
  | n + 1, j, acc => .step (chunk k j) (fun x => acc * gcprod k j x * μ j)
      (fun c => rpgm μ n (j + 1) (c * (μ j)⁻¹))

/-- the masked running-product reader with mask sequence `μ` (`⌈N/k⌉ - 1` CoT steps) -/
def runningProductMasked (μ : ℕ → G) : GScheme G N G G := rpgm (N := N) k μ ((N + k - 1) / k - 1) 0 1

variable {k}

lemma rpgm_local (hk : 0 < k) (μ : ℕ → G) :
    ∀ n j (acc : G), GScheme.Local k (rpgm (N := N) k μ n j acc) := by
  intro n; induction n with
  | zero => intro j acc; exact ⟨card_chunk_le hk j, gcprod_dependsOn j acc⟩
  | succ n ih =>
    intro j acc
    refine ⟨card_chunk_le hk j, ?_, fun c => ih _ _⟩
    intro x y h
    have := gcprod_dependsOn (N := N) (k := k) j acc x y h
    simp only at this ⊢
    rw [this]

lemma gcprod_mul_take (x : GInp G N) (j s : ℕ) :
    gcprod k j x * (((List.ofFn x).drop ((j + 1) * k)).take ((s + 1) * k)).prod =
      (((List.ofFn x).drop (j * k)).take ((s + 1 + 1) * k)).prod := by
  rw [gcprod, ← List.prod_append]
  congr 1
  rw [show (s + 1 + 1) * k = k + (s + 1) * k by ring, List.take_add, List.drop_drop]
  congr 3; ring

lemma rpgm_eval (μ : ℕ → G) (x : GInp G N) : ∀ n j (acc : G),
    GScheme.eval (rpgm (N := N) k μ n j acc) x =
      acc * (((List.ofFn x).drop (j * k)).take ((n + 1) * k)).prod := by
  intro n; induction n with
  | zero => intro j acc; simp [rpgm, GScheme.eval, gcprod]
  | succ n ih =>
    intro j acc
    show GScheme.eval (rpgm k μ n (j + 1) (acc * gcprod k j x * μ j * (μ j)⁻¹)) x = _
    rw [mul_inv_cancel_right, ih, mul_assoc, gcprod_mul_take]

lemma rpgm_length (μ : ℕ → G) (x : GInp G N) : ∀ n j (acc : G),
    (GScheme.transcript (rpgm (N := N) k μ n j acc) x).length = n := by
  intro n; induction n with
  | zero => intro j acc; rfl
  | succ n ih => intro j acc; simp [rpgm, GScheme.transcript, ih]

lemma rpgm_token (μ : ℕ → G) (x : GInp G N) : ∀ n j (acc : G) s, s < n →
    (GScheme.transcript (rpgm (N := N) k μ n j acc) x)[s]? =
      some (acc * (((List.ofFn x).drop (j * k)).take ((s + 1) * k)).prod * μ (j + s)) := by
  intro n; induction n with
  | zero => intro j acc s hs; omega
  | succ n ih =>
    intro j acc s hs
    cases s with
    | zero => simp [rpgm, GScheme.transcript, gcprod]
    | succ s =>
      show (GScheme.transcript (rpgm k μ n (j + 1) (acc * gcprod k j x * μ j * (μ j)⁻¹)) x)[s]? = _
      rw [mul_inv_cancel_right, ih _ _ s (by omega), mul_assoc acc, gcprod_mul_take,
        show j + 1 + s = j + (s + 1) by ring]

lemma rpgm_avoids (μ : ℕ → G) (i : Fin N) : ∀ n j (acc : G), i.val / k < j →
    GScheme.Avoids i (rpgm (N := N) k μ n j acc) := by
  intro n; induction n with
  | zero => intro j acc h; simp [rpgm, GScheme.Avoids, chunk]; omega
  | succ n ih => intro j acc h; exact ⟨by simp [chunk]; omega, fun c => ih _ _ (by omega)⟩

lemma rpgm_privateRead (hk : 0 < k) (μ : ℕ → G) : ∀ n j (acc : G) (Q : Finset (Fin N)),
    (∀ i ∈ Q, i.val / k < j) → j + n < (N + k - 1) / k →
      GScheme.PrivateRead Q (rpgm (N := N) k μ n j acc) := by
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
    · intro c; apply rpgm_avoids; simp [Nat.mul_div_cancel _ hk]
    · intro i hi; rcases mem_union.mp hi with h | h
      · have := hQ i h; omega
      · simp [chunk] at h; omega

/-- **Construction (masked running product).** For every mask sequence `μ`, the reader is
`k`-local, private-read (tree-uniform sense, hence branch- and run-private), solves the word problem and
emits exactly `⌈N/k⌉ - 1` tokens. -/
theorem runningProductMasked_spec (hk : 0 < k) (hN : 0 < N) (μ : ℕ → G) :
    GScheme.Local k (runningProductMasked (N := N) k μ) ∧
      GScheme.PrivateRead ∅ (runningProductMasked (N := N) k μ) ∧
      (∀ x, GScheme.eval (runningProductMasked (N := N) k μ) x = (List.ofFn x).prod) ∧
      ∀ x, (GScheme.transcript (runningProductMasked (N := N) k μ) x).length =
        (N + k - 1) / k - 1 := by
  have hm : 1 ≤ (N + k - 1) / k := by rw [Nat.le_div_iff_mul_le hk]; omega
  refine ⟨rpgm_local hk μ _ _ _, rpgm_privateRead hk μ _ _ _ ∅ (by simp) (by omega), ?_,
    fun x => rpgm_length μ x _ _ _⟩
  intro x
  unfold runningProductMasked
  rw [rpgm_eval, one_mul, zero_mul, List.drop_zero, Nat.sub_add_cancel hm]
  rw [List.take_of_length_le]
  simp only [List.length_ofFn]
  have h1 := Nat.div_add_mod (N + k - 1) k
  have h2 := Nat.mod_lt (N + k - 1) hk
  rw [mul_comm] at h1
  generalize (N + k - 1) / k * k = P at h1 ⊢
  generalize (N + k - 1) % k = R at h1 h2
  omega

/-- **Exactness for group word problems with a private seed.** If the mask `μ ρ` restricted to the
`⌈N/k⌉ - 1` CoT steps is an injective function of the `r` seed bits, the masked running-product
reader leaks exactly `I[X; C] = (⌈N/k⌉ - 1) · log |G| - r · log 2`, matching the lower bound
`GScheme.mutualInfo_lower_bound(_run)`. -/
theorem runningProductMasked_mutualInfo [Nontrivial G] {r : ℕ} (hk : 0 < k) (hN : 0 < N) (D : ℕ)
    (hD : (N + k - 1) / k - 1 ≤ D) (μ : (Fin r → ZMod 2) → ℕ → G)
    (hμ : Function.Injective (fun ρ => fun j : Fin ((N + k - 1) / k - 1) => μ ρ j)) :
    mi (gunif G N r) (fun ω : GOmega G N r => ω.1)
        (fun ω => pad D (GScheme.transcript (runningProductMasked (N := N) k (μ ω.2)) ω.1)) =
      ((N + k - 1) / k - 1 : ℕ) * Real.log (Fintype.card G) - r * Real.log 2 := by
  set M := (N + k - 1) / k - 1 with hM
  have hspec := fun ρ => runningProductMasked_spec (G := G) (N := N) hk hN (μ ρ)
  have hlenD : ∀ (ρ : Fin r → ZMod 2) x,
      (GScheme.transcript (runningProductMasked (N := N) k (μ ρ)) x).length ≤ D := fun ρ x => by
    rw [(hspec ρ).2.2.2 x]; exact hD
  have hlow := GScheme.mutualInfo_lower_bound (r := r) (D := D) hk
    (fun ρ => runningProductMasked (N := N) k (μ ρ)) (fun ρ => (hspec ρ).1) (fun ρ => (hspec ρ).2.1)
    groupProd_coordInjective (fun ρ x => (hspec ρ).2.2.1 x) hlenD
  set C := fun ω : GOmega G N r => pad D (GScheme.transcript (runningProductMasked (N := N) k (μ ω.2)) ω.1)
  have hHC : H (gunif G N r) C ≤ M * Real.log (Fintype.card G) := by
    have := H_le_log_card (gunif G N r) C
      (univ.image (fun v : Fin M → G => pad D (List.ofFn v))) (by
        intro ω
        refine mem_image.mpr ⟨fun i => (GScheme.transcript (runningProductMasked (N := N) k (μ ω.2)) ω.1).get
          ⟨i, by rw [(hspec ω.2).2.2.2, ← hM]; exact i.isLt⟩, mem_univ _, ?_⟩
        show pad D _ = pad D _
        congr 1
        apply List.ext_get (by simp [(hspec ω.2).2.2.2, hM]); intro n h1 h2; simp)
    calc _ ≤ Real.log ((univ.image (fun v : Fin M → G => pad D (List.ofFn v))).card) := this
      _ ≤ Real.log ((Fintype.card G : ℝ) ^ M) := by
          apply Real.log_le_log (by exact_mod_cast (Finset.Nonempty.image univ_nonempty _).card_pos)
          have := card_image_le (s := (univ : Finset (Fin M → G)))
            (f := fun v : Fin M → G => pad D (List.ofFn v))
          rw [card_univ, Fintype.card_fun, Fintype.card_fin] at this
          exact_mod_cast this
      _ = M * Real.log (Fintype.card G) := by rw [Real.log_pow]
  -- `(X, C)` determines the seed
  have hXC : H (gunif G N r) (fun ω : GOmega G N r => (ω.1, C ω)) =
      H (gunif G N r) (fun ω => ω) := by
    apply H_congr
    intro ω ω'
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
      simp only at h1 h2
      have ht := pad_inj (hlenD _ _) (hlenD _ _) h2
      rw [h1] at ht
      have hseed : ω.2 = ω'.2 := by
        apply hμ
        funext j
        have e := congrArg (fun l : List G => l[j.val]?) ht
        simp only [runningProductMasked] at e
        rw [rpgm_token _ _ _ _ _ _ j.isLt, rpgm_token _ _ _ _ _ _ j.isLt] at e
        simpa using e
      exact Prod.ext h1 hseed
    · rintro rfl; rfl
  have hid := H_gunif_id (Sig := G) (N := N) r
  have hHX := H_gX (Sig := G) (N := N) r
  have hup : mi (gunif G N r) (fun ω : GOmega G N r => ω.1) C ≤
      M * Real.log (Fintype.card G) - r * Real.log 2 := by
    unfold mi; rw [hXC, hid, hHX]; linarith
  exact le_antisymm hup hlow

/-- **Exact group leakage for every `r` with `2 ^ r ≤ |G| ^ (⌈N/k⌉ - 1)`.** Some masked
running-product reader (an injective mask exists exactly in this range) leaks exactly
`(⌈N/k⌉ - 1) · log |G| - r · log 2`, so the private-read lower bound is attained. -/
theorem runningProductMasked_exact [Nontrivial G] {r : ℕ} (hk : 0 < k) (hN : 0 < N) (D : ℕ)
    (hD : (N + k - 1) / k - 1 ≤ D) (hr : 2 ^ r ≤ Fintype.card G ^ ((N + k - 1) / k - 1)) :
    ∃ μ : (Fin r → ZMod 2) → ℕ → G,
      (∀ ρ, GScheme.Local k (runningProductMasked (N := N) k (μ ρ)) ∧
        GScheme.PrivateRead ∅ (runningProductMasked (N := N) k (μ ρ)) ∧
        (∀ x, GScheme.eval (runningProductMasked (N := N) k (μ ρ)) x = (List.ofFn x).prod)) ∧
      mi (gunif G N r) (fun ω : GOmega G N r => ω.1)
        (fun ω => pad D (GScheme.transcript (runningProductMasked (N := N) k (μ ω.2)) ω.1)) =
      ((N + k - 1) / k - 1 : ℕ) * Real.log (Fintype.card G) - r * Real.log 2 := by
  set M := (N + k - 1) / k - 1 with hM
  obtain ⟨e⟩ : Nonempty ((Fin r → ZMod 2) ↪ (Fin M → G)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin]
    exact hr
  let μ : (Fin r → ZMod 2) → ℕ → G := fun ρ j => if h : j < M then e ρ ⟨j, h⟩ else 1
  have hμ : Function.Injective (fun ρ => fun j : Fin M => μ ρ j) := by
    intro ρ ρ' h
    apply e.injective
    funext j
    have := congrFun h j
    simpa [μ, j.isLt] using this
  refine ⟨μ, fun ρ => ?_, runningProductMasked_mutualInfo hk hN D hD μ hμ⟩
  have := runningProductMasked_spec (G := G) (N := N) hk hN (μ ρ)
  exact ⟨this.1, this.2.1, this.2.2.1⟩

/-- the transcript of the masked running product on a fixed input determines the masks -/
lemma runningProductMasked_mask_eq (hk : 0 < k) (hN : 0 < N) (D : ℕ)
    (hD : (N + k - 1) / k - 1 ≤ D) (μ μ' : ℕ → G) (x : GInp G N)
    (h : pad D (GScheme.transcript (runningProductMasked (N := N) k μ) x) =
      pad D (GScheme.transcript (runningProductMasked (N := N) k μ') x))
    (j : Fin ((N + k - 1) / k - 1)) : μ j = μ' j := by
  have hl := fun ν => (runningProductMasked_spec (G := G) (N := N) hk hN ν).2.2.2 x
  have ht := pad_inj (by rw [hl]; exact hD) (by rw [hl]; exact hD) h
  have e := congrArg (fun l : List G => l[j.val]?) ht
  simp only [runningProductMasked] at e
  rw [rpgm_token _ _ _ _ _ _ j.isLt, rpgm_token _ _ _ _ _ _ j.isLt] at e
  simpa using e

/-- **Zero leakage with a balanced mask.** If the masks of the `⌈N/k⌉ - 1` CoT steps are uniform
on `G ^ (⌈N/k⌉ - 1)` (every mask vector has exactly `2 ^ r / |G| ^ (⌈N/k⌉ - 1)` seeds), the masked
running product leaks nothing: `I[X; C] = 0`. Such masks exist iff `|G| ^ (⌈N/k⌉ - 1)` divides
`2 ^ r` (`runningProductMasked_exact_zero` constructs one in that case). -/
theorem runningProductMasked_mutualInfo_balanced [Nontrivial G] {r : ℕ} (hk : 0 < k) (hN : 0 < N)
    (D : ℕ) (hD : (N + k - 1) / k - 1 ≤ D) (μ : (Fin r → ZMod 2) → ℕ → G)
    (hbal : ∀ v : Fin ((N + k - 1) / k - 1) → G,
      (univ.filter (fun ρ => (fun j : Fin ((N + k - 1) / k - 1) => μ ρ j) = v)).card *
        Fintype.card G ^ ((N + k - 1) / k - 1) = 2 ^ r) :
    mi (gunif G N r) (fun ω : GOmega G N r => ω.1)
        (fun ω => pad D (GScheme.transcript (runningProductMasked (N := N) k (μ ω.2)) ω.1)) = 0 := by
  set M := (N + k - 1) / k - 1 with hM
  have hspec := fun ρ => runningProductMasked_spec (G := G) (N := N) hk hN (μ ρ)
  set C := fun ω : GOmega G N r => pad D (GScheme.transcript (runningProductMasked (N := N) k (μ ω.2)) ω.1)
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hHC : H (gunif G N r) C ≤ M * Real.log (Fintype.card G) := by
    have := H_le_log_card (gunif G N r) C
      (univ.image (fun v : Fin M → G => pad D (List.ofFn v))) (by
        intro ω
        refine mem_image.mpr ⟨fun i => (GScheme.transcript (runningProductMasked (N := N) k (μ ω.2)) ω.1).get
          ⟨i, by rw [(hspec ω.2).2.2.2, ← hM]; exact i.isLt⟩, mem_univ _, ?_⟩
        show pad D _ = pad D _
        congr 1
        apply List.ext_get (by simp [(hspec ω.2).2.2.2, hM]); intro n h1 h2; simp)
    calc _ ≤ Real.log ((univ.image (fun v : Fin M → G => pad D (List.ofFn v))).card) := this
      _ ≤ Real.log ((Fintype.card G : ℝ) ^ M) := by
          apply Real.log_le_log (by exact_mod_cast (Finset.Nonempty.image univ_nonempty _).card_pos)
          have := card_image_le (s := (univ : Finset (Fin M → G)))
            (f := fun v : Fin M → G => pad D (List.ofFn v))
          rw [card_univ, Fintype.card_fun, Fintype.card_fin] at this
          exact_mod_cast this
      _ = M * Real.log (Fintype.card G) := by rw [Real.log_pow]
  have key : ∀ ω : GOmega G N r, pr (gunif G N r) (fun ω : GOmega G N r => (ω.1, C ω)) (ω.1, C ω) ≤
      1 / (Fintype.card G : ℝ) ^ (N + M) := by
    intro ω
    rw [pr_gunif]
    set F := univ.filter (fun ρ : Fin r → ZMod 2 =>
      (fun j : Fin M => μ ρ j) = (fun j : Fin M => μ ω.2 j))
    have hsub : univ.filter (fun ω' : GOmega G N r => (ω'.1, C ω') = (ω.1, C ω)) ⊆
        ({ω.1} : Finset (GInp G N)) ×ˢ F := by
      intro ω' hω'
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq] at hω'
      obtain ⟨h1, h2⟩ := hω'
      refine mem_product.mpr ⟨by simp [h1], ?_⟩
      simp only [F, mem_filter, mem_univ, true_and]
      funext j
      simp only [C] at h2
      rw [h1] at h2
      exact runningProductMasked_mask_eq hk hN D hD _ _ ω.1 h2 j
    have hcard := card_le_card hsub
    rw [card_product, card_singleton, one_mul] at hcard
    have hF := hbal (fun j : Fin M => μ ω.2 j)
    have hcr : ((univ.filter (fun ω' : GOmega G N r => (ω'.1, C ω') = (ω.1, C ω))).card : ℝ) *
        (Fintype.card G : ℝ) ^ M ≤ 2 ^ r := by
      have : (univ.filter (fun ω' : GOmega G N r => (ω'.1, C ω') = (ω.1, C ω))).card *
          Fintype.card G ^ M ≤ 2 ^ r := by
        rw [← hF]; exact Nat.mul_le_mul_right _ hcard
      exact_mod_cast this
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_add]
    nlinarith [pow_pos hG N]
  have hHXC : ((N : ℝ) + M) * Real.log (Fintype.card G) ≤
      H (gunif G N r) (fun ω : GOmega G N r => (ω.1, C ω)) := by
    have := H_ge_of_pr_le (gunif G N r) _ (q := 1 / (Fintype.card G : ℝ) ^ (N + M))
      (by positivity) (fun ω _ => key ω)
    rw [one_div, Real.log_inv, neg_neg, Real.log_pow] at this
    push_cast at this; linarith
  have hHX := H_gX (Sig := G) (N := N) r
  have hnn := mi_nonneg (gunif G N r) (fun ω : GOmega G N r => ω.1) C
  have hup : mi (gunif G N r) (fun ω : GOmega G N r => ω.1) C ≤ 0 := by
    unfold mi; rw [hHX]; nlinarith
  exact le_antisymm hup hnn

/-- **Zero leakage is attained whenever `|G| ^ (⌈N/k⌉ - 1)` divides `2 ^ r`** (e.g. every
`2`-group, including parity, once `r ≥ (⌈N/k⌉ - 1) · log₂ |G|`). -/
theorem runningProductMasked_exact_zero [Nontrivial G] {r : ℕ} (hk : 0 < k) (hN : 0 < N) (D : ℕ)
    (hD : (N + k - 1) / k - 1 ≤ D) (hdvd : Fintype.card G ^ ((N + k - 1) / k - 1) ∣ 2 ^ r) :
    ∃ μ : (Fin r → ZMod 2) → ℕ → G,
      (∀ ρ, GScheme.Local k (runningProductMasked (N := N) k (μ ρ)) ∧
        GScheme.PrivateRead ∅ (runningProductMasked (N := N) k (μ ρ)) ∧
        (∀ x, GScheme.eval (runningProductMasked (N := N) k (μ ρ)) x = (List.ofFn x).prod)) ∧
      mi (gunif G N r) (fun ω : GOmega G N r => ω.1)
        (fun ω => pad D (GScheme.transcript (runningProductMasked (N := N) k (μ ω.2)) ω.1)) = 0 := by
  set M := (N + k - 1) / k - 1 with hM
  obtain ⟨q, hq⟩ := hdvd
  have hc : Fintype.card (Fin r → ZMod 2) = Fintype.card ((Fin M → G) × Fin q) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, hq]
  let E := Fintype.equivOfCardEq hc
  let μ : (Fin r → ZMod 2) → ℕ → G := fun ρ j => if h : j < M then (E ρ).1 ⟨j, h⟩ else 1
  have hvec : ∀ ρ, (fun j : Fin M => μ ρ j) = (E ρ).1 := by
    intro ρ; funext j; simp [μ, j.isLt]
  have hbal : ∀ v : Fin M → G,
      (univ.filter (fun ρ => (fun j : Fin M => μ ρ j) = v)).card * Fintype.card G ^ M = 2 ^ r := by
    intro v
    have h1 : (univ.filter (fun ρ => (fun j : Fin M => μ ρ j) = v)).card =
        (univ.filter (fun p : (Fin M → G) × Fin q => p.1 = v)).card := by
      apply Finset.card_equiv E
      intro ρ; simp [hvec]
    have h2 : (univ.filter (fun p : (Fin M → G) × Fin q => p.1 = v)) =
        ({v} : Finset (Fin M → G)) ×ˢ (univ : Finset (Fin q)) := by
      ext p; simp only [mem_filter, mem_univ, true_and, mem_product, mem_singleton, and_true]
    rw [h1, h2, card_product, card_singleton, card_univ, Fintype.card_fin, one_mul, hq, mul_comm]
  refine ⟨μ, fun ρ => ?_, runningProductMasked_mutualInfo_balanced hk hN D hD μ hbal⟩
  have := runningProductMasked_spec (G := G) (N := N) hk hN (μ ρ)
  exact ⟨this.1, this.2.1, this.2.2.1⟩

end RunningProductMasked

/-! ## 6. The covert length tax is attained (exactness) -/

namespace GScheme

variable {N : ℕ} {Sig : Type} [Fintype Sig] [DecidableEq Sig] {Y Tok Tok' : Type}

/-- prepend input-free filler steps that write the fixed tokens `l` -/
def prefixConst : List Tok → GScheme Sig N Tok Y → GScheme Sig N Tok Y
  | [], τ => τ
  | a :: l, τ => step ∅ (fun _ => a) (fun _ => prefixConst l τ)

lemma prefixConst_eval : ∀ (l : List Tok) (τ : GScheme Sig N Tok Y) (x : GInp Sig N),
    eval (prefixConst l τ) x = eval τ x
  | [], _, _ => rfl
  | _ :: l, τ, x => prefixConst_eval l τ x

lemma prefixConst_transcript : ∀ (l : List Tok) (τ : GScheme Sig N Tok Y) (x : GInp Sig N),
    transcript (prefixConst l τ) x = l ++ transcript τ x
  | [], _, _ => rfl
  | a :: l, τ, x => by
    show a :: transcript (prefixConst l τ) x = _
    rw [prefixConst_transcript l τ x]; rfl

lemma prefixConst_local {k : ℕ} : ∀ (l : List Tok) {τ : GScheme Sig N Tok Y},
    Local k τ → Local k (prefixConst l τ)
  | [], _, h => h
  | _ :: l, _, h => ⟨by simp, fun _ _ _ => rfl, fun _ => prefixConst_local l h⟩

lemma prefixConst_privateRead : ∀ (l : List Tok) {Q : Finset (Fin N)} {τ : GScheme Sig N Tok Y},
    PrivateRead Q τ → PrivateRead Q (prefixConst l τ)
  | [], _, _, h => h
  | _ :: l, _, _, h => ⟨Or.inl rfl, fun _ => by rw [union_empty]; exact prefixConst_privateRead l h⟩

/-- relabel tokens along an injection `φ` with left inverse `ψ` -/
def mapTok (φ : Tok → Tok') (ψ : Tok' → Tok) : GScheme Sig N Tok Y → GScheme Sig N Tok' Y
  | answer S g => answer S g
  | step S f nx => step S (fun x => φ (f x)) (fun t' => mapTok φ ψ (nx (ψ t')))

section MapTok

variable {φ : Tok → Tok'} {ψ : Tok' → Tok} (hψφ : ∀ t, ψ (φ t) = t)
include hψφ

lemma mapTok_eval : ∀ (τ : GScheme Sig N Tok Y) (x : GInp Sig N),
    eval (mapTok φ ψ τ) x = eval τ x
  | answer _ _, _ => rfl
  | step _ f nx, x => by
    show eval (mapTok φ ψ (nx (ψ (φ (f x))))) x = eval (nx (f x)) x
    rw [hψφ]; exact mapTok_eval (nx (f x)) x

lemma mapTok_transcript : ∀ (τ : GScheme Sig N Tok Y) (x : GInp Sig N),
    transcript (mapTok φ ψ τ) x = (transcript τ x).map φ
  | answer _ _, _ => rfl
  | step _ f nx, x => by
    show φ (f x) :: transcript (mapTok φ ψ (nx (ψ (φ (f x))))) x =
      (f x :: transcript (nx (f x)) x).map φ
    rw [hψφ, mapTok_transcript (nx (f x)) x]; rfl

end MapTok

lemma mapTok_local {φ : Tok → Tok'} {ψ : Tok' → Tok} {k : ℕ} :
    ∀ {τ : GScheme Sig N Tok Y}, Local k τ → Local k (mapTok φ ψ τ)
  | answer _ _, h => h
  | step _ _ nx, h => ⟨h.1, fun x y hxy => by simp only; rw [h.2.1 x y hxy],
      fun _ => mapTok_local (h.2.2 _)⟩

lemma mapTok_avoids {φ : Tok → Tok'} {ψ : Tok' → Tok} {i : Fin N} :
    ∀ {τ : GScheme Sig N Tok Y}, Avoids i τ → Avoids i (mapTok φ ψ τ)
  | answer _ _, h => h
  | step _ _ _nx, h => ⟨h.1, fun _ => mapTok_avoids (h.2 _)⟩

lemma mapTok_privateRead {φ : Tok → Tok'} {ψ : Tok' → Tok} :
    ∀ {Q : Finset (Fin N)} {τ : GScheme Sig N Tok Y}, PrivateRead Q τ →
      PrivateRead Q (mapTok φ ψ τ)
  | _, answer _ _, h => h
  | _, step _ _ nx, h => by
    refine ⟨?_, fun _ => mapTok_privateRead (h.2 _)⟩
    rcases h.1 with h1 | ⟨i, hiS, hiQ, hav⟩
    · exact Or.inl h1
    · exact Or.inr ⟨i, hiS, hiQ, fun _ => mapTok_avoids (hav _)⟩

end GScheme

section CovertTight

variable {N : ℕ}

/-- a bit as a `1`-bit token -/
def bitTok (t : ZMod 2) : Fin (2 ^ 1) := if t = 0 then 0 else 1

/-- a `1`-bit token as a bit -/
def tokBit (b : Fin (2 ^ 1)) : ZMod 2 := if b = 0 then 0 else 1

lemma tokBit_bitTok : ∀ t : ZMod 2, tokBit (bitTok t) = t := by decide

/-- **The covert parity tax is attained.** For every public matrix `A` over `𝔽₂`, `k ≥ 1`, `N ≥ 1`
there is a reader with `B = 1`-bit tokens and fixed length `T = rank A + ⌈N/k⌉ - 1` that, for every
consistent right-hand side `c` and every covert input `x`, writes a decodable solution of
`A y = c` (filler steps reading no input) and then runs chunked running parity on `x`. It is
`k`-local and private-read (in the strongest, tree-uniform sense). -/
theorem xorsat_covert_parity_tax_attained {m n k : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (hk : 0 < k) (hN : 0 < N) :
    ∃ (τ : (Fin m → ZMod 2) → GScheme (ZMod 2) N (Fin (2 ^ 1)) (ZMod 2))
      (dec : List (Fin (2 ^ 1)) → (Fin n → ZMod 2)),
      (∀ c, GScheme.Local k (τ c)) ∧ (∀ c, GScheme.PrivateRead ∅ (τ c)) ∧
      (∀ c x, GScheme.eval (τ c) x = ∑ i, x i) ∧
      (∀ c ∈ LinearMap.range A.mulVecLin, ∀ x,
        A.mulVec (dec (GScheme.transcript (τ c) x)) = c) ∧
      (∀ c x, (GScheme.transcript (τ c) x).length = A.rank + ((N + k - 1) / k - 1)) := by
  classical
  have hcard : Fintype.card {c // c ∈ LinearMap.range A.mulVecLin} =
      Fintype.card (Fin A.rank → Fin (2 ^ 1)) := by
    rw [Fintype.card_subtype, CoTFootprint.XorsatLowerBound.card_range_filter, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, pow_one]
  let E := Fintype.equivOfCardEq hcard
  let code : (Fin m → ZMod 2) → Fin A.rank → Fin (2 ^ 1) := fun c =>
    if h : c ∈ LinearMap.range A.mulVecLin then E ⟨c, h⟩ else fun _ => 0
  let sol : (Fin m → ZMod 2) → (Fin n → ZMod 2) := fun c =>
    if h : c ∈ LinearMap.range A.mulVecLin then Classical.choose (LinearMap.mem_range.mp h) else 0
  let base : GScheme (ZMod 2) N (Fin (2 ^ 1)) (ZMod 2) :=
    GScheme.mapTok bitTok tokBit (Scheme.toG (runningParity (N := N) k 0 (fun _ => 0)))
  let dec : List (Fin (2 ^ 1)) → (Fin n → ZMod 2) := fun l =>
    sol (E.symm (fun i => (l[i.val]?).getD 0)).1
  have hspec := runningParity_spec (N := N) (k := k) (r := 0) hk hN (fun _ => 0)
  refine ⟨fun c => GScheme.prefixConst (List.ofFn (code c)) base, dec, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    exact GScheme.prefixConst_local _ (GScheme.mapTok_local (Scheme.local_toG hspec.1))
  · intro c
    exact GScheme.prefixConst_privateRead _
      (GScheme.mapTok_privateRead (Scheme.privateRead_toG hspec.2.1))
  · intro c x
    rw [GScheme.prefixConst_eval, GScheme.mapTok_eval tokBit_bitTok, Scheme.eval_toG]
    exact hspec.2.2.1 x
  · intro c hc x
    have hv : (fun i : Fin A.rank =>
        ((GScheme.transcript (GScheme.prefixConst (List.ofFn (code c)) base) x)[i.val]?).getD 0) =
        E ⟨c, hc⟩ := by
      funext i
      rw [GScheme.prefixConst_transcript, List.getElem?_append_left (by simp)]
      simp [code, hc]
    show A.mulVec (sol (E.symm _).1) = c
    rw [hv, Equiv.symm_apply_apply]
    simp only [sol, dif_pos hc]
    have := Classical.choose_spec (LinearMap.mem_range.mp hc)
    rwa [Matrix.mulVecLin_apply] at this
  · intro c x
    rw [GScheme.prefixConst_transcript, List.length_append, List.length_ofFn,
      GScheme.mapTok_transcript tokBit_bitTok, List.length_map, Scheme.transcript_toG,
      hspec.2.2.2 x]

/-- **Exact covert parity tax.** Over all `k`-local readers whose runs are private (per-run,
filler steps allowed) that compute covert parity on `N` bits and write, with fixed length `T` and
`B`-bit tokens, a decodable solution of the public system `A y = c` for every consistent `c`
(independent of the covert input), the least possible `B · T` is exactly `rank A + ⌈N/k⌉ - 1`. -/
theorem xorsat_covert_parity_tax_exact {m n k : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (hk : 0 < k) (hN : 0 < N) :
    IsLeast {s : ℕ | ∃ (B T : ℕ)
        (τ : (Fin m → ZMod 2) → GScheme (ZMod 2) N (Fin (2 ^ B)) (ZMod 2))
        (dec : List (Fin (2 ^ B)) → (Fin n → ZMod 2)),
        (∀ c, GScheme.Local k (τ c)) ∧ (∀ c x, GScheme.RunPrivate ∅ (τ c) x) ∧
        (∀ c x, GScheme.eval (τ c) x = ∑ i, x i) ∧
        (∀ c ∈ LinearMap.range A.mulVecLin, ∀ x,
          A.mulVec (dec (GScheme.transcript (τ c) x)) = c) ∧
        (∀ c x, (GScheme.transcript (τ c) x).length = T) ∧ s = B * T}
      (A.rank + ((N + k - 1) / k - 1)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨τ, dec, hL, hP, hC, hdec, hT⟩ := xorsat_covert_parity_tax_attained (N := N) A hk hN
    exact ⟨1, A.rank + ((N + k - 1) / k - 1), τ, dec, hL, fun c x => (hP c).runPrivate x, hC,
      hdec, hT, by ring⟩
  · rintro s ⟨B, T, τ, dec, hL, hP, hC, hdec, hT, rfl⟩
    exact xorsat_covert_parity_tax_run A τ hk hL hP hC dec hdec hT

end CovertTight

/-! ## 7. Re-reading readers: the ceiling law holds when `N ≤ 2k`

The rounding question (`I[X;C] ≥ ⌈N/k⌉ - 1 - r` for re-reading readers when `k ∤ N`) is open in
general. When `⌈N/k⌉ ≤ 2` it holds, even in the per-transcript (min-entropy) form: the answer step
of a transcript class reads at most `k < N` positions, so some position `j` is not read by it, and
flipping `j` inside the class would keep the answer but flip the parity. Hence every class has at
most half of the inputs. (For `⌈N/k⌉ = 3` the per-transcript form is false:
`reread_counterexample`.) -/

namespace Scheme

variable {N : ℕ} {Tok : Type}

/-- the read set of the answer step reached by the run of `x` -/
def ansSet : Scheme N Tok → Inp N → Finset (Fin N)
  | answer S _, _ => S
  | step _ f nx, x => ansSet (nx (f x)) x

lemma ansSet_card_le {k : ℕ} : ∀ (τ : Scheme N Tok), Local k τ → ∀ x, (ansSet τ x).card ≤ k
  | answer _ _, h, _ => h.1
  | step _ f nx, h, x => ansSet_card_le (nx (f x)) (h.2.2 _) x

/-- two inputs with the same transcript that agree on the final read set get the same answer -/
lemma eval_eq_of_transcript_eq {k : ℕ} : ∀ (τ : Scheme N Tok), Local k τ → ∀ z z' : Inp N,
    transcript τ z = transcript τ z' → (∀ i ∈ ansSet τ z, z i = z' i) → eval τ z = eval τ z'
  | answer _ _, h, z, z', _, hag => h.2 z z' hag
  | step _ f nx, h, z, z', ht, hag => by
    rw [transcript_step, transcript_step, List.cons.injEq] at ht
    obtain ⟨h1, h2⟩ := ht
    show eval (nx (f z)) z = eval (nx (f z')) z'
    rw [← h1] at h2 ⊢
    exact eval_eq_of_transcript_eq (nx (f z)) (h.2.2 _) z z' h2 hag

lemma ansSet_eq_of_transcript_eq : ∀ (τ : Scheme N Tok) (y x : Inp N),
    transcript τ y = transcript τ x → ansSet τ y = ansSet τ x
  | answer _ _, _, _, _ => rfl
  | step _ f nx, y, x, ht => by
    rw [transcript_step, transcript_step, List.cons.injEq] at ht
    obtain ⟨h1, h2⟩ := ht
    show ansSet (nx (f y)) y = ansSet (nx (f x)) x
    rw [h1] at h2 ⊢
    exact ansSet_eq_of_transcript_eq (nx (f x)) y x h2

/-- **Half law (all readers, re-reading allowed).** If `k < N`, every transcript class of a
correct `k`-local scheme has at most `2 ^ (N - 1)` inputs. -/
theorem fiber_card_mul_two_le (τ : Scheme N Tok) {k : ℕ} (hkN : k < N) (hL : Local k τ)
    (hC : Computes τ) (π : List Tok) :
    (univ.filter (fun x => transcript τ x = π)).card * 2 ≤ 2 ^ N := by
  rcases (univ.filter (fun x : Inp N => transcript τ x = π)).eq_empty_or_nonempty with h | ⟨x0, hx0⟩
  · simp [h]
  · have hx0' := (mem_filter.mp hx0).2
    obtain ⟨j, hj⟩ : ∃ j, j ∉ ansSet τ x0 := by
      by_contra hne; push Not at hne
      have : (univ : Finset (Fin N)) ⊆ ansSet τ x0 := fun j _ => hne j
      have := card_le_card this
      rw [card_univ, Fintype.card_fin] at this
      have := ansSet_card_le τ hL x0; omega
    set L := univ.filter (fun x : Inp N => transcript τ x = π)
    have hdisj : Disjoint L (L.image (fun x => flip x j)) := by
      rw [disjoint_left]
      intro z hz hz'
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hz'
      simp only [L, mem_filter, mem_univ, true_and] at hz hy
      have hjy : j ∉ ansSet τ y := by
        rw [ansSet_eq_of_transcript_eq τ y x0 (hy.trans hx0'.symm)]; exact hj
      have he := eval_eq_of_transcript_eq τ hL y (flip y j) (hy.trans hz.symm)
        (fun i hi => (flip_apply_ne y (show i ≠ j from fun e => hjy (e ▸ hi))).symm)
      rw [hC, hC] at he
      exact parity_flip_ne y j he.symm
    have hu := card_le_univ (L ∪ L.image (fun x => flip x j))
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ (flip_injective j), card_Inp] at hu
    omega

/-- **Ceiling law for re-reading readers when `N ≤ 2k`, per-transcript form.** For every correct
`k`-local scheme (re-reading allowed) with `N ≤ 2k`, every transcript has probability
`≤ 2 ^ -(⌈N/k⌉ - 1)`. -/
theorem transcript_fiber_le_small (τ : Scheme N Tok) {k : ℕ} (hk : 0 < k) (hN2 : N ≤ 2 * k)
    (hL : Local k τ) (hC : Computes τ) (π : List Tok) :
    (univ.filter (fun x => transcript τ x = π)).card * 2 ^ ((N + k - 1) / k - 1) ≤ 2 ^ N := by
  rcases le_or_gt N k with hNk | hkN
  · have : (N + k - 1) / k - 1 = 0 := by
      have : (N + k - 1) / k ≤ 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred hk]; omega
      omega
    rw [this, pow_zero, mul_one]
    have := card_le_univ (univ.filter (fun x : Inp N => transcript τ x = π))
    rwa [card_Inp] at this
  · have : (N + k - 1) / k - 1 = 1 := by
      have h1 : (N + k - 1) / k ≤ 2 := by
        rw [Nat.div_le_iff_le_mul_add_pred hk]; omega
      have h2 : 2 ≤ (N + k - 1) / k := by
        rw [Nat.le_div_iff_mul_le hk]; omega
      omega
    rw [this, pow_one]
    exact fiber_card_mul_two_le τ hkN hL hC π

end Scheme

section SmallReread

open CoTFootprint.FiniteEntropy Real

variable {N : ℕ} {Tok : Type} [Fintype Tok]

/-- **Seeded per-transcript (min-entropy) law for re-reading readers when `N ≤ 2k`.** Under uniform
`(X, R)`, every transcript has probability `≤ 2 ^ -(⌈N/k⌉ - 1)`, with no private-read hypothesis. -/
theorem pr_transcript_le_small {k r D : ℕ} (hk : 0 < k) (hN2 : N ≤ 2 * k)
    (τ : (Fin r → ZMod 2) → Scheme N Tok)
    (hL : ∀ ρ, Scheme.Local k (τ ρ)) (hC : ∀ ρ, Scheme.Computes (τ ρ))
    (hD : ∀ ρ x, (Scheme.transcript (τ ρ) x).length ≤ D) (ω : Omega N r) :
    pr (unif N r) (fun ω : Omega N r => pad D (Scheme.transcript (τ ω.2) ω.1))
      (pad D (Scheme.transcript (τ ω.2) ω.1)) ≤ 1 / 2 ^ ((N + k - 1) / k - 1) :=
  pr_transcript_le_of_fiber τ hD
    (fun ρ l => Scheme.transcript_fiber_le_small (τ ρ) hk hN2 (hL ρ) (hC ρ) l) ω

/-- **Ceiling law for re-reading readers when `N ≤ 2k`.** Every correct adaptive `k`-local reader
(re-reading allowed, any seed, any token alphabet) with `N ≤ 2k` leaks
`I[X; C] ≥ ⌈N/k⌉ - 1 - r` bits. Together with `CoTFootprint.Reread` (`k ∣ N`), the rounding question is open only
for `N > 2k` with `k ∤ N` (e.g. `(N, k) = (5, 2), (7, 2), (7, 3), (8, 3)`). -/
theorem mutualInfo_lower_bound_reread_small {k r D : ℕ} (hk : 0 < k) (hN2 : N ≤ 2 * k)
    (τ : (Fin r → ZMod 2) → Scheme N Tok)
    (hL : ∀ ρ, Scheme.Local k (τ ρ)) (hC : ∀ ρ, Scheme.Computes (τ ρ))
    (hD : ∀ ρ x, (Scheme.transcript (τ ρ) x).length ≤ D) :
    (((N + k - 1) / k - 1 : ℕ) - (r : ℝ)) * Real.log 2 ≤
      mi (unif N r) (fun ω : Omega N r => ω.1)
        (fun ω : Omega N r => pad D (Scheme.transcript (τ ω.2) ω.1)) :=
  mutualInfo_lower_of_fiber τ hD
    (fun ρ l => Scheme.transcript_fiber_le_small (τ ρ) hk hN2 (hL ρ) (hC ρ) l)

end SmallReread

/-! ## 8. The covert length tax for **all** readers (re-reading allowed)

The re-reading law (`CoTFootprint.Reread`) gives `H(C) ≥ N/k - 1` bits for every correct `k`-local reader, so
each public instance needs at least `2 ^ (N/k - 1)` distinct transcripts. Counting as in
`GScheme.covert_length_tax` gives `B · T ≥ rank A + N/k - 1` over the reals, and since `B · T` and
`rank A` are integers this is `B · T ≥ rank A + ⌈N/k⌉ - 1`: the ceiling comes for free. -/

namespace GScheme

variable {N : ℕ} {Tok : Type}

/-- a binary-alphabet parity scheme as a `Scheme` -/
def toS : GScheme (ZMod 2) N Tok (ZMod 2) → Scheme N Tok
  | answer S g => Scheme.answer S g
  | step S f nx => Scheme.step S f (fun t => toS (nx t))

lemma transcript_toS : ∀ (τ : GScheme (ZMod 2) N Tok (ZMod 2)) (x : Inp N),
    Scheme.transcript τ.toS x = transcript τ x
  | answer _ _, _ => rfl
  | step _ f nx, x => by
    show f x :: Scheme.transcript (nx (f x)).toS x = f x :: transcript (nx (f x)) x
    rw [transcript_toS (nx (f x)) x]

lemma eval_toS : ∀ (τ : GScheme (ZMod 2) N Tok (ZMod 2)) (x : Inp N),
    Scheme.eval τ.toS x = eval τ x
  | answer _ _, _ => rfl
  | step _ f nx, x => eval_toS (nx (f x)) x

lemma local_toS {k : ℕ} : ∀ {τ : GScheme (ZMod 2) N Tok (ZMod 2)}, Local k τ → Scheme.Local k τ.toS
  | answer _ _, h => h
  | step _ _ _nx, h => ⟨h.1, h.2.1, fun t => local_toS (h.2.2 t)⟩

end GScheme

section TaxReread

open CoTFootprint.FiniteEntropy Real

variable {N : ℕ} {Tok : Type} [Fintype Tok]

/-- **Many transcripts (all readers).** A correct `k`-local parity scheme (re-reading allowed)
produces at least `2 ^ (N/k - 1)` distinct transcripts. -/
theorem Scheme.log_card_transcripts_ge {k : ℕ} (hk : 0 < k) (τ : Scheme N Tok)
    (hL : Scheme.Local k τ) (hC : Scheme.Computes τ) :
    ((N : ℝ) / k - 1) * Real.log 2 ≤
      Real.log ((univ.image (fun x : Inp N => Scheme.transcript τ x)).card) := by
  set D := univ.sup (fun x : Inp N => (Scheme.transcript τ x).length)
  have hD : ∀ (ρ : Fin 0 → ZMod 2) x, (Scheme.transcript ((fun _ => τ) ρ) x).length ≤ D :=
    fun ρ x => le_sup (f := fun x : Inp N => (Scheme.transcript τ x).length) (mem_univ x)
  have h := mutualInfo_lower_bound_reread (r := 0) hk (fun _ => τ) (fun _ => hL) (fun _ => hC) hD
  set C := fun ω : Omega N 0 => pad D (Scheme.transcript τ ω.1)
  have hX : H (unif N 0) (fun ω : Omega N 0 => ω.1) ≤
      H (unif N 0) (fun ω : Omega N 0 => (ω.1, C ω)) :=
    H_comp_le (unif N 0) (fun ω : Omega N 0 => (ω.1, C ω)) Prod.fst
  have hHC : H (unif N 0) C ≤
      Real.log ((univ.image (fun x : Inp N => pad D (Scheme.transcript τ x))).card) :=
    H_le_log_card (unif N 0) C _ (fun ω => mem_image_of_mem _ (mem_univ ω.1))
  have hcard : (univ.image (fun x : Inp N => pad D (Scheme.transcript τ x))).card ≤
      (univ.image (fun x : Inp N => Scheme.transcript τ x)).card := by
    have : univ.image (fun x : Inp N => pad D (Scheme.transcript τ x)) =
        (univ.image (fun x : Inp N => Scheme.transcript τ x)).image (pad D) := by
      rw [image_image]; rfl
    rw [this]; exact card_image_le
  have hpos : (0 : ℝ) < (univ.image (fun x : Inp N => pad D (Scheme.transcript τ x))).card := by
    exact_mod_cast (univ_nonempty.image _).card_pos
  have hcardR : ((univ.image (fun x : Inp N => pad D (Scheme.transcript τ x))).card : ℝ) ≤
      ((univ.image (fun x : Inp N => Scheme.transcript τ x)).card : ℝ) := by exact_mod_cast hcard
  have hlog := Real.log_le_log hpos hcardR
  simp only [Nat.cast_zero, sub_zero] at h
  unfold mi at h
  linarith

/-- **Covert length tax, counting form, all readers.** If the transcript of every public instance
in `Fam` determines a correct public answer (distinct instances have disjoint answer sets) and the
same `k`-local reader (re-reading allowed) computes covert parity on `N` bits, with all transcripts
of length `T`, then `|Fam| ≤ |Tok| ^ T` and `|Fam| · 2 ^ (N/k - 1) ≤ |Tok| ^ T`. -/
theorem GScheme.covert_length_tax_reread {P Sol : Type} (Fam : Finset P)
    (τ : P → GScheme (ZMod 2) N Tok (ZMod 2)) {k T : ℕ} (hk : 0 < k)
    (hL : ∀ a, GScheme.Local k (τ a)) (hC : ∀ a x, GScheme.eval (τ a) x = ∑ i, x i)
    (ok : P → Sol → Prop) (dec : List Tok → Sol)
    (hdec : ∀ a ∈ Fam, ∀ x, ok a (dec (GScheme.transcript (τ a) x)))
    (hdisj : ∀ a ∈ Fam, ∀ a' ∈ Fam, ∀ s, ok a s → ok a' s → a = a')
    (hT : ∀ a x, (GScheme.transcript (τ a) x).length = T) :
    Fam.card ≤ Fintype.card Tok ^ T ∧
      (Fam.card : ℝ) * Real.exp (((N : ℝ) / k - 1) * Real.log 2) ≤ (Fintype.card Tok : ℝ) ^ T := by
  let Ps : P → Finset (List Tok) := fun a => univ.image (GScheme.transcript (τ a))
  have hdisjoint : (Fam : Set P).PairwiseDisjoint Ps := by
    intro a ha a' ha' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro l h1 h2
    obtain ⟨x, -, rfl⟩ := mem_image.mp h1
    obtain ⟨x', -, hx'⟩ := mem_image.mp h2
    exact hne (hdisj a ha a' ha' _ (hdec a ha x) (hx' ▸ hdec a' ha' x'))
  have hsub : Fam.biUnion Ps ⊆ univ.image (fun v : Fin T → Tok => List.ofFn v) := by
    intro l hl
    obtain ⟨a, -, hla⟩ := mem_biUnion.mp hl
    obtain ⟨x, -, rfl⟩ := mem_image.mp hla
    refine mem_image.mpr ⟨fun i => (GScheme.transcript (τ a) x).get ⟨i, by rw [hT]; exact i.isLt⟩,
      mem_univ _, ?_⟩
    apply List.ext_get (by simp [hT]); intro n h1 h2; simp
  have hcard := card_le_card hsub
  rw [card_biUnion hdisjoint] at hcard
  have himg := card_image_le (s := (univ : Finset (Fin T → Tok))) (f := fun v => List.ofFn v)
  rw [card_univ, Fintype.card_fun, Fintype.card_fin] at himg
  have htot : ∑ a ∈ Fam, (Ps a).card ≤ Fintype.card Tok ^ T := hcard.trans himg
  have hpos : ∀ a, 1 ≤ (Ps a).card := fun a => (univ_nonempty.image _).card_pos
  have hmany : ∀ a, Real.exp (((N : ℝ) / k - 1) * Real.log 2) ≤ ((Ps a).card : ℝ) := by
    intro a
    have h := Scheme.log_card_transcripts_ge hk (τ a).toS (GScheme.local_toS (hL a))
      (fun x => by rw [GScheme.eval_toS]; exact hC a x)
    have he : (univ.image (fun x : Inp N => Scheme.transcript (τ a).toS x)) = Ps a := by
      simp only [Ps, GScheme.transcript_toS]
    rw [he] at h
    have hp : (0 : ℝ) < (Ps a).card := by exact_mod_cast hpos a
    calc Real.exp (((N : ℝ) / k - 1) * Real.log 2) ≤ Real.exp (Real.log ((Ps a).card)) :=
          Real.exp_le_exp.mpr h
      _ = _ := Real.exp_log hp
  refine ⟨?_, ?_⟩
  · calc Fam.card = ∑ _a ∈ Fam, 1 := by simp
      _ ≤ ∑ a ∈ Fam, (Ps a).card := Finset.sum_le_sum (fun a _ => hpos a)
      _ ≤ _ := htot
  · calc (Fam.card : ℝ) * Real.exp (((N : ℝ) / k - 1) * Real.log 2)
        = ∑ _a ∈ Fam, Real.exp (((N : ℝ) / k - 1) * Real.log 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ Fam, ((Ps a).card : ℝ) := Finset.sum_le_sum (fun a _ => hmany a)
      _ ≤ (Fintype.card Tok : ℝ) ^ T := by exact_mod_cast htot

/-- **Covert parity tax for all `k`-local readers (re-reading allowed, no private-read
hypothesis).** `rank A + ⌈N/k⌉ - 1 ≤ B · T`. With `xorsat_covert_parity_tax_attained` this is
exact over all `k`-local readers. -/
theorem xorsat_covert_parity_tax_reread {m n B T k : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (τ : (Fin m → ZMod 2) → GScheme (ZMod 2) N (Fin (2 ^ B)) (ZMod 2)) (hk : 0 < k)
    (hL : ∀ c, GScheme.Local k (τ c)) (hC : ∀ c x, GScheme.eval (τ c) x = ∑ i, x i)
    (dec : List (Fin (2 ^ B)) → (Fin n → ZMod 2))
    (hdec : ∀ c ∈ LinearMap.range A.mulVecLin, ∀ x, A.mulVec (dec (GScheme.transcript (τ c) x)) = c)
    (hT : ∀ c x, (GScheme.transcript (τ c) x).length = T) :
    A.rank + ((N + k - 1) / k - 1) ≤ B * T := by
  obtain ⟨h1, h2⟩ := GScheme.covert_length_tax_reread
    (univ.filter (· ∈ LinearMap.range A.mulVecLin)) τ hk hL hC (fun c y => A.mulVec y = c) dec
    (fun c hc x => hdec c (mem_filter.mp hc).2 x) (fun c _ c' _ y hy hy' => hy.symm.trans hy') hT
  rw [CoTFootprint.XorsatLowerBound.card_range_filter, Fintype.card_fin, ← pow_mul] at h1
  have hRB : A.rank ≤ B * T := (Nat.pow_le_pow_iff_right (by norm_num)).mp h1
  rw [CoTFootprint.XorsatLowerBound.card_range_filter, Fintype.card_fin] at h2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- take logarithms: `rank · log 2 + (N/k - 1) log 2 ≤ B T log 2`
  have hlog := Real.log_le_log (by positivity) h2
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at hlog
  push_cast at hlog
  rw [Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hreal : (N : ℝ) / k ≤ ((B * T - A.rank : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hRB]; push_cast
    have : ((A.rank : ℝ) + ((N : ℝ) / k - 1)) * Real.log 2 ≤ ((B : ℝ) * T) * Real.log 2 := by
      nlinarith
    have := le_of_mul_le_mul_right this hl2
    linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hNat : N ≤ k * (B * T - A.rank + 1) := by
    have : (N : ℝ) ≤ k * (((B * T - A.rank : ℕ) : ℝ) + 1) := by
      rw [div_le_iff₀ hkpos] at hreal; linarith
    exact_mod_cast this
  have : (N + k - 1) / k ≤ B * T - A.rank + 1 := by
    rw [Nat.div_le_iff_le_mul_add_pred hk]
    have := Nat.add_le_add_right hNat (k - 1)
    rw [mul_comm] at this; omega
  omega

/-- **Exact covert parity tax over all `k`-local readers.** The least `B · T` over all correct
`k`-local readers (re-reading allowed, no privacy assumption) that also write a decodable solution
of `A y = c` for every consistent `c` (fixed length, `B`-bit tokens, independent inputs) is
exactly `rank A + ⌈N/k⌉ - 1`. -/
theorem xorsat_covert_parity_tax_exact_all {m n k : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (hk : 0 < k) (hN : 0 < N) :
    IsLeast {s : ℕ | ∃ (B T : ℕ)
        (τ : (Fin m → ZMod 2) → GScheme (ZMod 2) N (Fin (2 ^ B)) (ZMod 2))
        (dec : List (Fin (2 ^ B)) → (Fin n → ZMod 2)),
        (∀ c, GScheme.Local k (τ c)) ∧
        (∀ c x, GScheme.eval (τ c) x = ∑ i, x i) ∧
        (∀ c ∈ LinearMap.range A.mulVecLin, ∀ x,
          A.mulVec (dec (GScheme.transcript (τ c) x)) = c) ∧
        (∀ c x, (GScheme.transcript (τ c) x).length = T) ∧ s = B * T}
      (A.rank + ((N + k - 1) / k - 1)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨τ, dec, hL, -, hC, hdec, hT⟩ := xorsat_covert_parity_tax_attained (N := N) A hk hN
    exact ⟨1, A.rank + ((N + k - 1) / k - 1), τ, dec, hL, hC, hdec, hT, by ring⟩
  · rintro s ⟨B, T, τ, dec, hL, hC, hdec, hT, rfl⟩
    exact xorsat_covert_parity_tax_reread A τ hk hL hC dec hdec hT

/-- **Covert parity tax for randomized readers, every seed, all `k`-local readers.** No private-read
hypothesis (re-reading allowed). A reader with an `r`-bit private seed `ρ` (read sets, tokens,
answer and even the public decoder may depend on `ρ`; the transcript length `T ρ` is fixed per
seed) pays the full tax on every seed: `rank A + ⌈N/k⌉ - 1 ≤ B · T ρ`. No `- r` loss occurs in
this worst-case (fixed-length, independent-input) form. -/
theorem xorsat_covert_parity_tax_seeded {m n B k r : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (τ : (Fin r → ZMod 2) → (Fin m → ZMod 2) → GScheme (ZMod 2) N (Fin (2 ^ B)) (ZMod 2))
    (hk : 0 < k) (hL : ∀ ρ c, GScheme.Local k (τ ρ c))
    (hC : ∀ ρ c x, GScheme.eval (τ ρ c) x = ∑ i, x i)
    (dec : (Fin r → ZMod 2) → List (Fin (2 ^ B)) → (Fin n → ZMod 2))
    (hdec : ∀ ρ, ∀ c ∈ LinearMap.range A.mulVecLin, ∀ x,
      A.mulVec (dec ρ (GScheme.transcript (τ ρ c) x)) = c)
    (T : (Fin r → ZMod 2) → ℕ) (hT : ∀ ρ c x, (GScheme.transcript (τ ρ c) x).length = T ρ)
    (ρ : Fin r → ZMod 2) :
    A.rank + ((N + k - 1) / k - 1) ≤ B * T ρ :=
  xorsat_covert_parity_tax_reread A (τ ρ) hk (hL ρ) (hC ρ) (dec ρ) (hdec ρ) (hT ρ)

end TaxReread

end CoTFootprint
