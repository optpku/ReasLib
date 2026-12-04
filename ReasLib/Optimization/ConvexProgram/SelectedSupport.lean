/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Changyu Zou, Chenyi Li, Guangxuan Pan, Pengfei Hao, Qiming Dai, Shu Miao, Siyuan Shao, Suwu Wu, Wanli Ma, Weiran Shi, Xinyi Guo, Xuran Sun, Yifan Bai, Yijie Wang, Yunfei Zhang, Yunxi Duan, Yuhao Jiang, Zebo Liu, Zhiyan Wang, Zichen Wang, xdedlhqhw
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@2ae8a0b0a2013b5f0bdd6a482d1872d2aa1a5462:ReasBook/Books/ConvexAnalysis_Rockafellar_1970/README.md (Contributors).
-/

module

public import ReasLib.Optimization.ConvexProgram.AffineFeasibility
public import ReasLib.Analysis.Convex.TopExtension.Real

import ReasLib.Analysis.Convex.Function.Pointwise
import ReasLib.Analysis.Convex.InequalityAlternative
import ReasLib.Analysis.Convex.MixedInequalityAlternative
import ReasLib.Data.EReal.FiniteSum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Supporting inequalities on the affine-feasible slice

For an ordinary convex program, the affine-feasible slice consists of points in the constraint
set that satisfy the affine inequalities and the equalities. The objective gap and inequality
functions extend by positive infinity outside the constraint set. These extensions are proper
convex when the constraint set is nonempty.

If the optimal value is finite and there is a point on the slice satisfying every nonaffine
inequality strictly, a convex theorem of alternatives yields a weighted sum that is nonnegative
on the slice. The objective gap has positive weight and the nonaffine inequalities have
nonnegative weights. Given a relative-interior witness for the affine constraints, the mixed
alternative supplies a certificate that also includes the affine inequalities and both signs of
the equalities. On the slice the equality terms vanish, and the certificate can be written using
the original inequality functions with nonnegative weights.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 21.
-/

public section

open scoped BigOperators Pointwise

namespace BookOrdinaryConvexProgram

/-- Extend the objective gap by positive infinity off the constraint set. -/
@[expose] noncomputable def objectiveGapExtension
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (v : ℝ) :
    (Fin n → ℝ) → EReal :=
  extendRealByTop P.constraintSet (fun x ↦ P.objective x - v)

/-- Extend an inequality constraint by positive infinity off the constraint set. -/
@[expose] noncomputable def inequalityExtension
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (i : Fin r) :
    (Fin n → ℝ) → EReal :=
  extendRealByTop P.constraintSet (P.inequalityConstraint i)

private lemma proper_objectiveGapExtension
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (v : ℝ)
    (hconstraint_nonempty : P.constraintSet.Nonempty) :
    ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
      (objectiveGapExtension P v) := by
  have hobjective_gap_convexOn :
      ConvexOn ℝ P.constraintSet (fun x ↦ P.objective x - v) := by
    -- Subtracting a fixed constant is the same as adding the constant `-v`.
    simp only [sub_eq_add_neg]
    exact P.objective_convexOn.add_const (-v)
  -- Subtracting the fixed scalar `v` preserves convexity of the objective branch on `C`.
  simpa [objectiveGapExtension] using
    (properConvexFunctionOn_extendRealByTop
      (C := P.constraintSet) hconstraint_nonempty hobjective_gap_convexOn)

private lemma proper_inequalityExtension
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (i : Fin r)
    (hconstraint_nonempty : P.constraintSet.Nonempty) :
    ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
      (inequalityExtension P i) := by
  -- This is the same indicator-extension argument applied to the `i`th convex inequality branch.
  simpa [inequalityExtension] using
    (properConvexFunctionOn_extendRealByTop
      (C := P.constraintSet) hconstraint_nonempty (P.inequalityConstraint_convexOn i))

private lemma not_exists_below_optimalValue_with_affineWitness
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) {v : ℝ}
    (hoptimal : P.optimalValue = (v : EReal)) :
    ¬ ∃ x : Fin n → ℝ,
      x ∈ P.constraintSet ∧
        P.objective x < v ∧
          (∀ i ∈ P.nonaffineInequalityIndices, P.inequalityConstraint i x < 0) ∧
            (∀ i : {i : Fin r // i ∉ P.nonaffineInequalityIndices},
              affineInequalityRepresentative P i x ≤ 0) ∧
                (∀ j : Fin (m - r),
                  equalityConstraintRepresentative P j x = 0) := by
  intro hbad
  rcases hbad with ⟨x, hxC, hxObj, hstrict, hAffine, hEq⟩
  have hineq : ∀ i : Fin r, P.inequalityConstraint i x ≤ 0 := by
    intro i
    by_cases hi : i ∈ P.nonaffineInequalityIndices
    · -- On the nonaffine block, the assumed strict inequality is stronger than feasibility.
      exact le_of_lt (hstrict i hi)
    · -- Outside that block, the chosen affine representative agrees with the original inequality.
      let iAffine : {i : Fin r // i ∉ P.nonaffineInequalityIndices} := ⟨i, hi⟩
      have hEqAffine :
          P.inequalityConstraint i x =
            affineInequalityRepresentative P iAffine x :=
        affineInequalityRepresentative_eqOn P iAffine hxC
      simpa [iAffine, hEqAffine] using hAffine iAffine
  have hEqOriginal : ∀ j : Fin (m - r), P.equalityConstraint j x = 0 := by
    intro j
    -- Equality representatives transfer the zero equalities back to the original program data.
    have hEqRep :
        P.equalityConstraint j x =
          equalityConstraintRepresentative P j x :=
      equalityConstraintRepresentative_eqOn P j hxC
    simpa [hEqRep] using hEq j
  exact
    P.not_exists_feasible_objective_lt_optimalValue hoptimal
      ⟨x, ⟨hxC, hineq, hEqOriginal⟩, hxObj⟩

/-- On a nonempty constraint set, extending the objective gap and each inequality
constraint by positive infinity yields proper convex functions on the whole space. -/
lemma proper_objectiveGap_and_inequality_extensions
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (v : ℝ)
    (hconstraint_nonempty : P.constraintSet.Nonempty) :
    ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
        (objectiveGapExtension P v) ∧
      (∀ i : Fin r,
        ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
          (inequalityExtension P i)) := by
  constructor
  · -- The shifted objective branch is proper convex once `P.constraintSet` has a point.
    exact proper_objectiveGapExtension P v hconstraint_nonempty
  · intro i
    -- The same indicator-extension argument applies to each convex inequality branch.
    exact proper_inequalityExtension P i hconstraint_nonempty

/-- The objective gap extended by positive infinity outside the affine-feasible slice. -/
@[expose] noncomputable def affineRestrictedObjectiveGap
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (v : ℝ) :
    (Fin n → ℝ) → EReal :=
  fun x ↦
    objectiveGapExtension P v x +
      extendedIndicator (affineFeasibleSet P) x

/-- Strict feasibility supplies a finite value of the affine-restricted objective gap. -/
lemma exists_affineRestrictedObjectiveGap_lt_top
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (v : ℝ)
    (hstrict_feasible : P.HasStrictFeasiblePointOnNonaffineInequalityIndices) :
    ∃ x0 : Fin n → ℝ,
      x0 ∈ affineFeasibleSet P ∧
        affineRestrictedObjectiveGap P v x0 < (⊤ : EReal) := by
  rcases
      affineFeasibleSet_nonempty_of_strict_nonaffine
        P hstrict_feasible with
    ⟨x0, hx0⟩
  have hx0C : x0 ∈ P.constraintSet := hx0.1
  have hindicator_zero :
      extendedIndicator (affineFeasibleSet P) x0 = 0 := by
    -- The absorbed-block indicator vanishes on the chosen selected-feasible witness.
    exact extendedIndicator_of_mem hx0
  have hobjective_gap_top :
      (((P.objective x0 - v : ℝ)) : EReal) < (⊤ : EReal) := by
    -- The shifted objective branch is finite at every point of `P.constraintSet`.
    have hobjective_ne_top : (((P.objective x0 : ℝ)) : EReal) ≠ (⊤ : EReal) := by
      simp
    have hneg_ne_top : (((-v : ℝ)) : EReal) ≠ (⊤ : EReal) := by
      simp
    have hsum_lt_top :
        (((P.objective x0 : ℝ)) : EReal) + (((-v : ℝ)) : EReal) < (⊤ : EReal) :=
      EReal.add_lt_top hobjective_ne_top hneg_ne_top
    simpa [sub_eq_add_neg, EReal.coe_neg] using hsum_lt_top
  have hx0_top :
      affineRestrictedObjectiveGap P v x0 < (⊤ : EReal) := by
    -- At the same witness, the reduced strict-only objective is the finite shifted objective plus
    -- the vanishing selected-set indicator.
    simpa [affineRestrictedObjectiveGap,
      objectiveGapExtension,
      extendRealByTop, hx0C, hindicator_zero] using
      hobjective_gap_top
  exact ⟨x0, hx0, hx0_top⟩

/-- The affine-restricted objective gap is proper convex under strict feasibility. -/
lemma proper_affineRestrictedObjectiveGap
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (v : ℝ)
    (hstrict_feasible : P.HasStrictFeasiblePointOnNonaffineInequalityIndices) :
    ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
      (affineRestrictedObjectiveGap P v) := by
  classical
  rcases
      exists_affineRestrictedObjectiveGap_lt_top
        P v hstrict_feasible with
    ⟨x0, hx0, hx0_top⟩
  have hobjective_proper :
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
        (objectiveGapExtension P v) := by
    -- The selected witness still lies in `P.constraintSet`, so the shifted objective branch is
    -- proper on the ambient space.
    exact proper_objectiveGapExtension P v ⟨x0, hx0.1⟩
  have hindicator_proper :
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
        (extendedIndicator (affineFeasibleSet P)) := by
    -- The indicator is proper convex because the absorbed affine/equality feasible set is convex
    -- and nonempty.
    exact
      properConvexFunctionOn_extendedIndicator_of_convex_of_nonempty
        (convex_affineFeasibleSet P)
        ⟨x0, hx0⟩
  let fTwo : Fin 2 → (Fin n → ℝ) → EReal := fun i ↦
    if i = 0 then objectiveGapExtension P v
    else extendedIndicator (affineFeasibleSet P)
  have hproperTwo :
      ∀ i : Fin 2,
        ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fTwo i) := by
    intro i
    fin_cases i
    · simpa [fTwo] using hobjective_proper
    · simpa [fTwo] using hindicator_proper
  have hsum_top :
      (∑ i : Fin 2, fTwo i x0) < (⊤ : EReal) := by
    simpa [affineRestrictedObjectiveGap, fTwo, Fin.sum_univ_two] using hx0_top
  -- The reduced strict-only objective is the two-term sum of the shifted objective branch and the
  -- absorbed affine/equality indicator, with a common finite witness `x0`.
  unfold affineRestrictedObjectiveGap
  simpa [fTwo, Fin.sum_univ_two] using
    (properConvexFunctionOn_sum_of_exists_ne_top
      (f := fTwo) hproperTwo ⟨x0, (lt_top_iff_ne_top.mp hsum_top)⟩)

/-- A finite optimal value and strict feasibility for the nonaffine constraints give a supporting inequality on the affine-feasible slice with positive objective weight. -/
lemma exists_positiveScaledSupport_on_affineFeasibleSet
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) {v : ℝ}
    [Fintype {i : Fin r // i ∈ P.nonaffineInequalityIndices}]
    (hoptimal : P.optimalValue = (v : EReal))
    (hstrict_feasible : P.HasStrictFeasiblePointOnNonaffineInequalityIndices) :
    ∃ t : ℝ,
      ∃ alpha : {i : Fin r // i ∈ P.nonaffineInequalityIndices} → ℝ,
        0 < t ∧
          (∀ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices}, 0 ≤ alpha i) ∧
            (∀ x : Fin n → ℝ,
              x ∈ affineFeasibleSet P →
                0 ≤ t * (P.objective x - v) +
                  ∑ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices},
                    alpha i * P.inequalityConstraint i.1 x) := by
  classical
  rcases
      exists_strict_nonaffine_with_affineWitness P hstrict_feasible with
    ⟨x0, hx0Constraint, hstrict0, hAffine0, hEq0⟩
  have hconstraint_nonempty : P.constraintSet.Nonempty := ⟨x0, hx0Constraint⟩
  let C := affineFeasibleSet P
  let I : Type := {i : Fin r // i ∈ P.nonaffineInequalityIndices}
  let J : Type := Option I
  let eJ : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let fStrict : Fin (Fintype.card J) → (Fin n → ℝ) → EReal :=
    fun k ↦
      match eJ.symm k with
      | none => objectiveGapExtension P v
      | some i => inequalityExtension P i.1
  have hC_convex : Convex ℝ C := by
    -- The absorbed affine/equality block is convex by construction.
    simpa [C] using convex_affineFeasibleSet P
  have hC_nonempty : C.Nonempty := by
    -- The original strict-feasible point already belongs to the absorbed selected set.
    simpa [C] using
      affineFeasibleSet_nonempty_of_strict_nonaffine
        P hstrict_feasible
  have hfStrict :
      ∀ k : Fin (Fintype.card J),
        ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fStrict k) := by
    intro k
    cases hk : eJ.symm k with
    | none =>
        -- The objective-gap indicator branch is proper convex on the ambient space.
        simpa [fStrict, hk] using
          proper_objectiveGapExtension P v
            hconstraint_nonempty
    | some i =>
        -- Every nonaffine inequality branch has the same proper-convex indicator extension.
        simpa [fStrict, hk] using
          proper_inequalityExtension P i.1
            hconstraint_nonempty
  have hdomStrict :
      ∀ k : Fin (Fintype.card J),
        euclideanRelativeInterior_fin n C ⊆
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fStrict k) := by
    intro k x hxri
    have hxC_selected : x ∈ C :=
      intrinsicInterior_subset (euclideanRelativeInterior_fin_eq_intrinsicInterior n _ ▸ hxri)
    have hxSelected :
        x ∈ affineFeasibleSet P := by
      simpa [C] using hxC_selected
    rcases hxSelected with ⟨hxConstraint, _, _⟩
    cases hk : eJ.symm k with
    | none =>
        -- On the selected set, the objective-gap indicator branch is finite because points stay
        -- inside `P.constraintSet`.
        have hdom_obj :
            x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ))
              (objectiveGapExtension P v) := by
          change
            ∃ μ,
              (x, μ) ∈ epigraph (S := (Set.univ : Set (Fin n → ℝ)))
                (objectiveGapExtension P v)
          refine ⟨P.objective x - v, ?_⟩
          refine
            (mem_epigraph_univ_iff
              (f := objectiveGapExtension P v)).2 ?_
          simp [objectiveGapExtension,
            extendRealByTop, hxConstraint]
        simpa [fStrict, hk] using hdom_obj
    | some i =>
        -- The same finiteness argument works for each nonaffine inequality branch.
        have hdom_ineq :
            x ∈ effectiveDomain (Set.univ : Set (Fin n → ℝ))
              (inequalityExtension P i.1) := by
          change
            ∃ μ,
              (x, μ) ∈ epigraph (S := (Set.univ : Set (Fin n → ℝ)))
                (inequalityExtension P i.1)
          refine ⟨P.inequalityConstraint i.1 x, ?_⟩
          refine
            (mem_epigraph_univ_iff
              (f := inequalityExtension P i.1)).2 ?_
          simp [inequalityExtension,
            extendRealByTop, hxConstraint]
        simpa [fStrict, hk] using hdom_ineq
  have hAlt :=
    ConvexInequality.xor_strictFeasible_nonneg_weightedSum
      C hC_convex (Fintype.card_pos_iff.mpr ⟨none⟩) fStrict hfStrict hdomStrict
  rw [xor_def] at hAlt
  have hnot_primal :
      ¬ ∃ x : Fin n → ℝ, x ∈ C ∧ ∀ k : Fin (Fintype.card J), fStrict k x < (0 : EReal) := by
    intro hprimal
    rcases hprimal with ⟨x, hxC, hxstrict⟩
    have hxSelected :
        x ∈ affineFeasibleSet P := by
      simpa [C] using hxC
    rcases hxSelected with ⟨hxConstraint, hAffine, hEq⟩
    refine not_exists_below_optimalValue_with_affineWitness P hoptimal ?_
    refine ⟨x, hxConstraint, ?_, ?_, hAffine, hEq⟩
    · -- The `none` branch of the strict family is exactly the objective-gap inequality.
      have hxobjective : fStrict (eJ none) x < (0 : EReal) := hxstrict (eJ none)
      have hxgap : ((P.objective x - v : ℝ) : EReal) < ((0 : ℝ) : EReal) := by
        simpa only [fStrict, Equiv.symm_apply_apply, objectiveGapExtension, extendRealByTop,
          if_pos hxConstraint, EReal.coe_zero] using hxobjective
      exact sub_neg.mp (EReal.coe_lt_coe_iff.mp hxgap)
    · intro i hi
      -- Every `some i` branch is the corresponding nonaffine inequality indicator extension.
      have hxi : fStrict (eJ (some ⟨i, hi⟩)) x < (0 : EReal) := hxstrict (eJ (some ⟨i, hi⟩))
      simpa [fStrict, inequalityExtension,
        extendRealByTop, hxConstraint] using hxi
  have hx0C : x0 ∈ C := by
    -- The chosen strict/weak witness belongs to the selected set by definition.
    simpa [C] using
      (show
          x0 ∈ affineFeasibleSet P from
        ⟨hx0Constraint, hAffine0, hEq0⟩)
  rcases hAlt with hprimal | hdual
  · exact False.elim (hnot_primal hprimal.1)
  · rcases hdual.1 with ⟨l, hl_nonneg, hl_nonzero, hmargin⟩
    let t : ℝ := l (eJ none)
    let alpha : {i : Fin r // i ∈ P.nonaffineInequalityIndices} → ℝ :=
      fun i ↦ l (eJ (some i))
    have ht_pos : 0 < t := by
      have ht_nonneg : 0 ≤ t := by
        simpa [t] using hl_nonneg (eJ none)
      by_contra ht_not_pos
      have ht_zero : t = 0 := by linarith
      have hsome_nonzero :
          ∃ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices}, l (eJ (some i)) ≠ 0 := by
        rcases hl_nonzero with ⟨k, hk_nonzero⟩
        cases hk : eJ.symm k with
        | none =>
            have hk_eq : k = eJ none := by
              apply_fun eJ at hk
              simpa using hk
            have : l k = 0 := by simpa [hk_eq, t, ht_zero]
            exact False.elim (hk_nonzero this)
        | some i =>
            have hk_eq : k = eJ (some i) := by
              apply_fun eJ at hk
              simpa using hk
            exact ⟨i, by simpa [hk_eq] using hk_nonzero⟩
      rcases hsome_nonzero with ⟨i0, hi0_nonzero⟩
      let realTerm : Fin (Fintype.card J) → ℝ :=
        fun k ↦
          match eJ.symm k with
          | none => l k * (P.objective x0 - v)
          | some i => l k * P.inequalityConstraint i.1 x0
      have hsum_coe :
          (((∑ k : Fin (Fintype.card J), realTerm k : ℝ) : ℝ) : EReal) =
            ∑ k : Fin (Fintype.card J), ((l k : ℝ) : EReal) * fStrict k x0 := by
        calc
          ((((∑ k : Fin (Fintype.card J), realTerm k : ℝ) : ℝ) : EReal))
              = ∑ k : Fin (Fintype.card J), (((realTerm k : ℝ) : EReal)) := by
                  exact
                    ereal_coe_sum (Finset.univ : Finset (Fin (Fintype.card J))) realTerm
          _ = ∑ k : Fin (Fintype.card J), ((l k : ℝ) : EReal) * fStrict k x0 := by
                refine Finset.sum_congr rfl ?_
                intro k hk
                cases hk' : eJ.symm k with
                | none =>
                    simp [realTerm, fStrict, hk', objectiveGapExtension,
                      extendRealByTop, hx0Constraint, EReal.coe_mul]
                | some i =>
                    simp [realTerm, fStrict, hk',
                      inequalityExtension,
                      extendRealByTop, hx0Constraint, EReal.coe_mul]
      have hsum_nonneg : 0 ≤ ∑ k : Fin (Fintype.card J), realTerm k := by
        have hsum_nonnegE :
            (0 : EReal) ≤ ((((∑ k : Fin (Fintype.card J), realTerm k : ℝ) : ℝ) : EReal)) := by
          calc
            (0 : EReal) ≤ ∑ k : Fin (Fintype.card J), ((l k : ℝ) : EReal) * fStrict k x0 :=
              hmargin x0 hx0C
            _ = ((((∑ k : Fin (Fintype.card J), realTerm k : ℝ) : ℝ) : EReal)) := by
                  symm
                  exact hsum_coe
        exact_mod_cast hsum_nonnegE
      have hterms_nonpos :
          ∀ k : Fin (Fintype.card J), realTerm k ≤ 0 := by
        intro k
        cases hk : eJ.symm k with
        | none =>
            have hk_eq : k = eJ none := by
              apply_fun eJ at hk
              simpa using hk
            simpa [realTerm, hk_eq, t, ht_zero]
        | some i =>
            have hk_eq : k = eJ (some i) := by
              apply_fun eJ at hk
              simpa using hk
            simpa [realTerm, hk_eq] using
              (mul_nonpos_of_nonneg_of_nonpos (hl_nonneg k) (le_of_lt (hstrict0 i.1 i.2)))
      have hi0_pos : 0 < l (eJ (some i0)) :=
        lt_of_le_of_ne (hl_nonneg (eJ (some i0))) (by simpa [eq_comm] using hi0_nonzero)
      have hterm_neg : realTerm (eJ (some i0)) < 0 := by
        -- The chosen strict-feasible point makes every nonaffine inequality branch negative.
        simpa [realTerm] using
          (mul_neg_of_pos_of_neg hi0_pos (hstrict0 i0.1 i0.2))
      have hrest_nonpos :
          Finset.sum (Finset.univ.erase (eJ (some i0))) realTerm ≤ 0 := by
        refine Finset.sum_nonpos ?_
        intro k hk
        exact hterms_nonpos k
      have hsplit :
          (∑ k : Fin (Fintype.card J), realTerm k) =
            realTerm (eJ (some i0)) +
              Finset.sum (Finset.univ.erase (eJ (some i0))) realTerm := by
        rw [add_comm]
        exact
          (Finset.sum_erase_add
            (s := Finset.univ)
            (a := eJ (some i0))
            (f := realTerm)
            (Finset.mem_univ (eJ (some i0)))).symm
      have hsum_neg : (∑ k : Fin (Fintype.card J), realTerm k) < 0 := by
        rw [hsplit]
        linarith
      exact not_lt_of_ge hsum_nonneg hsum_neg
    have halpha_nonneg :
        ∀ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices}, 0 ≤ alpha i := by
      intro i
      -- The nonaffine multipliers are inherited from the nonnegative Theorem 21.1 certificate.
      simpa [alpha] using hl_nonneg (eJ (some i))
    refine ⟨t, alpha, ht_pos, halpha_nonneg, ?_⟩
    intro x hxC
    have hxSelected :
        x ∈ affineFeasibleSet P := by
      simpa [C] using hxC
    rcases hxSelected with ⟨hxConstraint, _, _⟩
    let realTerm : Fin (Fintype.card J) → ℝ :=
      fun k ↦
        match eJ.symm k with
        | none => l k * (P.objective x - v)
        | some i => l k * P.inequalityConstraint i.1 x
    have hsum_coe :
        (((∑ k : Fin (Fintype.card J), realTerm k : ℝ) : ℝ) : EReal) =
          ∑ k : Fin (Fintype.card J), ((l k : ℝ) : EReal) * fStrict k x := by
      calc
        ((((∑ k : Fin (Fintype.card J), realTerm k : ℝ) : ℝ) : EReal))
            = ∑ k : Fin (Fintype.card J), (((realTerm k : ℝ) : EReal)) := by
                exact
                  ereal_coe_sum (Finset.univ : Finset (Fin (Fintype.card J))) realTerm
        _ = ∑ k : Fin (Fintype.card J), ((l k : ℝ) : EReal) * fStrict k x := by
              refine Finset.sum_congr rfl ?_
              intro k hk
              cases hk' : eJ.symm k with
              | none =>
                  simp [realTerm, fStrict, hk', objectiveGapExtension,
                    extendRealByTop, hxConstraint, EReal.coe_mul]
              | some i =>
                  simp [realTerm, fStrict, hk', inequalityExtension,
                    extendRealByTop, hxConstraint, EReal.coe_mul]
    have hsum_nonneg : 0 ≤ ∑ k : Fin (Fintype.card J), realTerm k := by
      have hsum_nonnegE :
          (0 : EReal) ≤ ((((∑ k : Fin (Fintype.card J), realTerm k : ℝ) : ℝ) : EReal)) := by
        calc
          (0 : EReal) ≤ ∑ k : Fin (Fintype.card J), ((l k : ℝ) : EReal) * fStrict k x :=
            hmargin x hxC
          _ = ((((∑ k : Fin (Fintype.card J), realTerm k : ℝ) : ℝ) : EReal)) := by
                symm
                exact hsum_coe
      exact_mod_cast hsum_nonnegE
    have hsum_split :
        (∑ k : Fin (Fintype.card J), realTerm k) =
          t * (P.objective x - v) +
            ∑ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices},
              alpha i * P.inequalityConstraint i.1 x := by
      calc
        (∑ k : Fin (Fintype.card J), realTerm k)
            = ∑ j : J,
                match j with
                | none => t * (P.objective x - v)
                | some i => alpha i * P.inequalityConstraint i.1 x := by
                    exact
                      Fintype.sum_equiv eJ.symm
                        realTerm
                        (fun j : J ↦
                          match j with
                          | none => t * (P.objective x - v)
                          | some i => alpha i * P.inequalityConstraint i.1 x)
                        (by
                          intro k
                          cases h : eJ.symm k with
                          | none =>
                              have hk_eq : k = eJ none := by
                                apply_fun eJ at h
                                simpa using h
                              simp [realTerm, t, hk_eq]
                          | some i =>
                              have hk_eq : k = eJ (some i) := by
                                apply_fun eJ at h
                                simpa using h
                              simp [realTerm, alpha, hk_eq])
        _ = t * (P.objective x - v) +
              ∑ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices},
                alpha i * P.inequalityConstraint i.1 x := by
              change
                (∑ j : Option I,
                  match j with
                  | none => t * (P.objective x - v)
                  | some i => alpha i * P.inequalityConstraint i.1 x) =
                    t * (P.objective x - v) +
                      ∑ i : I, alpha i * P.inequalityConstraint i.1 x
              exact
                Fintype.sum_option
                  (f := fun j : Option I ↦
                    match j with
                    | none => t * (P.objective x - v)
                    | some i => alpha i * P.inequalityConstraint i.1 x)
    -- Rewrite the Theorem 21.1 certificate on the selected set into the real-valued support
    -- inequality used by the later multiplier packaging step.
    rw [hsum_split] at hsum_nonneg
    exact hsum_nonneg

/-- The weighted sum of the objective gap and the nonaffine inequality constraints. -/
@[expose] noncomputable def nonaffineSupportExpression
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (v t : ℝ)
    [Fintype {i : Fin r // i ∈ P.nonaffineInequalityIndices}]
    (alpha : {i : Fin r // i ∈ P.nonaffineInequalityIndices} → ℝ) :
    (Fin n → ℝ) → ℝ :=
  fun x ↦
    t * (P.objective x - v) +
      ∑ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices},
        alpha i * P.inequalityConstraint i.1 x

/-- The support expression is convex on the constraint set under nonnegative weights. -/
lemma convexOn_nonaffineSupportExpression
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) {v t : ℝ}
    [Fintype {i : Fin r // i ∈ P.nonaffineInequalityIndices}]
    (alpha : {i : Fin r // i ∈ P.nonaffineInequalityIndices} → ℝ)
    (ht_nonneg : 0 ≤ t)
    (halpha_nonneg :
      ∀ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices}, 0 ≤ alpha i) :
    ConvexOn ℝ P.constraintSet
      (nonaffineSupportExpression P v t alpha) := by
  have hobjective_gap_convexOn :
      ConvexOn ℝ P.constraintSet (fun x ↦ P.objective x - v) := by
    -- Subtracting the fixed scalar `v` preserves convexity of the objective branch on `C`.
    simp only [sub_eq_add_neg]
    exact P.objective_convexOn.add_const (-v)
  have hscaled_objective_gap :
      ConvexOn ℝ P.constraintSet (fun x ↦ t * (P.objective x - v)) := by
    -- A nonnegative scalar multiple of the shifted objective stays convex on `C`.
    simpa [smul_eq_mul] using
      (ConvexOn.smul (c := t) (hc := ht_nonneg) hobjective_gap_convexOn)
  have hineq_term :
      ∀ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices},
        ConvexOn ℝ P.constraintSet (fun x ↦ alpha i * P.inequalityConstraint i.1 x) := by
    intro i
    -- Each nonaffine inequality branch stays convex after nonnegative scaling.
    simpa [smul_eq_mul] using
      (ConvexOn.smul (c := alpha i) (hc := halpha_nonneg i)
        (P.inequalityConstraint_convexOn i.1))
  have hineq_sum :
      ConvexOn ℝ P.constraintSet
        (fun x ↦
          ∑ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices},
            alpha i * P.inequalityConstraint i.1 x) := by
    classical
    have hs :
        ∀ s : Finset {i : Fin r // i ∈ P.nonaffineInequalityIndices},
          ConvexOn ℝ P.constraintSet
            (fun x ↦
              Finset.sum s (fun i ↦ alpha i * P.inequalityConstraint i.1 x)) := by
      intro s
      induction s using Finset.induction with
      | empty =>
          simpa using (convexOn_const (s := P.constraintSet) (c := (0 : ℝ)) P.convex_constraintSet)
      | @insert i s hi hs =>
          simp only [Finset.sum_insert hi]
          exact (hineq_term i).add hs
    simpa using hs Finset.univ
  -- The selected support expression is exactly the sum of the scaled objective gap and the
  -- nonaffine weighted inequality block.
  change
    ConvexOn ℝ P.constraintSet
      ((fun x ↦ t * (P.objective x - v)) +
        fun x ↦
          ∑ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices},
            alpha i * P.inequalityConstraint i.1 x)
  simpa [nonaffineSupportExpression] using
    ConvexOn.add hscaled_objective_gap hineq_sum

/-- The support expression extended by positive infinity off the constraint set. -/
@[expose] noncomputable def nonaffineSupportExtension
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (v t : ℝ)
    [Fintype {i : Fin r // i ∈ P.nonaffineInequalityIndices}]
    (alpha : {i : Fin r // i ∈ P.nonaffineInequalityIndices} → ℝ) :
    (Fin n → ℝ) → EReal :=
  extendRealByTop P.constraintSet
    (nonaffineSupportExpression P v t alpha)

/-- The support extension is proper convex for nonnegative weights on a nonempty constraint set. -/
lemma proper_nonaffineSupportExtension
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) {v t : ℝ}
    [Fintype {i : Fin r // i ∈ P.nonaffineInequalityIndices}]
    (alpha : {i : Fin r // i ∈ P.nonaffineInequalityIndices} → ℝ)
    (hconstraint_nonempty : P.constraintSet.Nonempty)
    (ht_nonneg : 0 ≤ t)
    (halpha_nonneg :
      ∀ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices}, 0 ≤ alpha i) :
    ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
      (nonaffineSupportExtension P v t alpha) := by
  have hconv :
      ConvexOn ℝ P.constraintSet
        (nonaffineSupportExpression P v t alpha) :=
    convexOn_nonaffineSupportExpression
      P alpha ht_nonneg halpha_nonneg
  -- The remaining affine/equality block can now be treated as a separate mixed-alternative
  -- problem over this proper convex strict branch.
  simpa [nonaffineSupportExtension] using
    (properConvexFunctionOn_extendRealByTop
      (C := P.constraintSet) hconstraint_nonempty hconv)

/-- A support bound on the affine slice rules out negative extended support at points that satisfy the affine constraints. -/
lemma not_exists_neg_support_with_affine_constraints
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) {v t : ℝ}
    [Fintype {i : Fin r // i ∈ P.nonaffineInequalityIndices}]
    (alpha : {i : Fin r // i ∈ P.nonaffineInequalityIndices} → ℝ)
    (hselected_support :
      ∀ x : Fin n → ℝ,
        x ∈ affineFeasibleSet P →
          0 ≤ t * (P.objective x - v) +
            ∑ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices},
              alpha i * P.inequalityConstraint i.1 x) :
    ¬ ∃ x : Fin n → ℝ,
        nonaffineSupportExtension P v t alpha x < (0 : EReal) ∧
          (∀ i : {i : Fin r // i ∉ P.nonaffineInequalityIndices},
            affineInequalityRepresentative P i x ≤ 0) ∧
            (∀ j : Fin (m - r),
              equalityConstraintRepresentative P j x = 0) := by
  intro hprimal
  rcases hprimal with ⟨x, hstrict_neg, hAffine, hEq⟩
  have hxC : x ∈ P.constraintSet := by
    -- A negative value of the indicator-extended strict branch can only occur on `P.constraintSet`.
    by_contra hxC
    simpa [nonaffineSupportExtension,
      extendRealByTop, hxC] using hstrict_neg
  have hxSelected : x ∈ affineFeasibleSet P := by
    -- The affine and equality side conditions say exactly that `x` lies in the selected slice.
    exact ⟨hxC, hAffine, hEq⟩
  have hxSupportNeg :
      nonaffineSupportExpression P v t alpha x < 0 := by
    -- On `P.constraintSet`, the indicator extension agrees with the real-valued support
    -- expression.
    have hxSupportNegE :
        (((nonaffineSupportExpression P v t alpha x : ℝ) : EReal)) <
          (0 : EReal) := by
      simpa [nonaffineSupportExtension,
        extendRealByTop, hxC] using hstrict_neg
    exact_mod_cast hxSupportNegE
  have hxSupportNonneg :
      0 ≤ nonaffineSupportExpression P v t alpha x := by
    -- The selected-slice support inequality forbids a negative strict-branch value.
    simpa [nonaffineSupportExpression] using hselected_support x hxSelected
  linarith

/-- A support bound on the affine slice rules out negative extended support on that slice. -/
lemma not_exists_mem_affineFeasibleSet_neg_support
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) {v t : ℝ}
    [Fintype {i : Fin r // i ∈ P.nonaffineInequalityIndices}]
    (alpha : {i : Fin r // i ∈ P.nonaffineInequalityIndices} → ℝ)
    (hselected_support :
      ∀ x : Fin n → ℝ,
        x ∈ affineFeasibleSet P →
          0 ≤ t * (P.objective x - v) +
            ∑ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices},
              alpha i * P.inequalityConstraint i.1 x) :
    ¬ ∃ x : Fin n → ℝ,
        x ∈ affineFeasibleSet P ∧
          nonaffineSupportExtension P v t alpha x < (0 : EReal) := by
  intro hprimal
  rcases hprimal with ⟨x, hxSelected, hxStrict⟩
  -- A negative strict-branch value on the selected slice contradicts the already isolated
  -- no-primal statement for the selected-support family.
  exact
    (not_exists_neg_support_with_affine_constraints P alpha hselected_support)
      ⟨x, hxStrict, hxSelected.2.1, hxSelected.2.2⟩

/-- A positively scaled nonaffine support inequality and a relative-interior affine witness
give a margin on the affine-feasible slice. The nonaffine support has positive weight,
and the affine inequalities and both signs of the equality constraints have nonnegative weights. -/
lemma exists_affineSliceMargin_of_nonaffineSupport
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) {v t : ℝ}
    [Fintype {i : Fin r // i ∈ P.nonaffineInequalityIndices}]
    [Fintype {i : Fin r // i ∉ P.nonaffineInequalityIndices}]
    (ht_pos : 0 < t)
    (alpha : {i : Fin r // i ∈ P.nonaffineInequalityIndices} → ℝ)
    (halpha_nonneg :
      ∀ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices}, 0 ≤ alpha i)
    (hselected_support :
      ∀ x : Fin n → ℝ,
        x ∈ affineFeasibleSet P →
          0 ≤ t * (P.objective x - v) +
            ∑ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices},
              alpha i * P.inequalityConstraint i.1 x)
    (hri_selected :
      ∃ x : Fin n → ℝ,
        x ∈ euclideanRelativeInterior_fin n
          (affineFeasibleSet P) ∧
          x ∈ P.constraintSet ∧
            (∀ i : {i : Fin r // i ∉ P.nonaffineInequalityIndices},
              affineInequalityRepresentative P i x ≤ 0) ∧
              (∀ j : Fin (m - r),
                equalityConstraintRepresentative P j x = 0)) :
    ∃ μ : ℝ,
      ∃ beta : {i : Fin r // i ∉ P.nonaffineInequalityIndices} → ℝ,
        ∃ etaPos etaNeg : Fin (m - r) → ℝ,
          0 < μ ∧
            (∀ i : {i : Fin r // i ∉ P.nonaffineInequalityIndices}, 0 ≤ beta i) ∧
            (∀ j : Fin (m - r), 0 ≤ etaPos j) ∧
            (∀ j : Fin (m - r), 0 ≤ etaNeg j) ∧
            (∀ x : Fin n → ℝ,
              x ∈ affineFeasibleSet P →
                0 ≤ μ * nonaffineSupportExpression P v t alpha x +
                  (∑ i : {i : Fin r // i ∉ P.nonaffineInequalityIndices},
                    beta i * affineInequalityRepresentative P i x) +
                  (∑ q : Fin (m - r),
                    etaPos q * equalityConstraintRepresentative P q x) +
                  ∑ q : Fin (m - r),
                    etaNeg q * (-equalityConstraintRepresentative P q x)) := by
  classical
  let C := affineFeasibleSet P
  let J := AffineFeasibilityIndex P
  let eJ : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let fStrict : Fin 1 → (Fin n → ℝ) → EReal :=
    fun _ => nonaffineSupportExtension P v t alpha
  let fAffine : Fin (Fintype.card J) → (Fin n → ℝ) → ℝ :=
    fun k x => affineFeasibilityFamily P (eJ.symm k) x
  rcases hri_selected with ⟨x0, hx0ri_selected, hx0C, hAffine0, hEq0⟩
  have hconstraint_nonempty : P.constraintSet.Nonempty := ⟨x0, hx0C⟩
  have hfStrict :
      ∀ i : Fin 1,
        ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fStrict i) := by
    intro i
    fin_cases i
    -- The selected-support strict branch is proper convex on the ambient space.
    simpa [fStrict] using
      proper_nonaffineSupportExtension
        P alpha hconstraint_nonempty (le_of_lt ht_pos) halpha_nonneg
  have hdomStrict :
      ∀ i : Fin 1,
        euclideanRelativeInterior_fin n C ⊆
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fStrict i) := by
    intro i x hxri
    fin_cases i
    have hxSelected : x ∈ C :=
      intrinsicInterior_subset (euclideanRelativeInterior_fin_eq_intrinsicInterior n C ▸ hxri)
    have hxConstraint : x ∈ P.constraintSet := hxSelected.1
    -- Every point of the selected slice still lies in `P.constraintSet`, so the indicator
    -- extension is finite there.
    change
      ∃ μ, (x, μ) ∈ epigraph (S := (Set.univ : Set (Fin n → ℝ)))
        (nonaffineSupportExtension P v t alpha)
    refine ⟨nonaffineSupportExpression P v t alpha x, ?_⟩
    refine
      (mem_epigraph_univ_iff
        (f := nonaffineSupportExtension P v t alpha)).2 ?_
    simp [nonaffineSupportExtension,
      extendRealByTop, hxConstraint]
  have hAffine :
      ∀ j : Fin (Fintype.card J), ∃ g : (Fin n → ℝ) →ᵃ[ℝ] ℝ, fAffine j = g := by
    intro j
    -- Reindex the pre-packaged combined affine family through `Fin`.
    simpa [fAffine] using
      affineFeasibilityFamily_isAffine P (eJ.symm j)
  have hFeasRi_selected :
      ∃ x : Fin n → ℝ,
        x ∈ euclideanRelativeInterior_fin n C ∧
          ∀ j : Fin (Fintype.card J), fAffine j x ≤ 0 := by
    rcases
        exists_ri_with_affineFeasibilityFamily_nonpos
          P ⟨x0, hx0ri_selected, hx0C, hAffine0, hEq0⟩ with
      ⟨x, hxri, hxAffine⟩
    refine ⟨x, hxri, ?_⟩
    intro j
    simpa [fAffine] using hxAffine (eJ.symm j)
  have hC_convex : Convex ℝ C := by
    -- The absorbed selected slice is convex because it is cut out by affine weak/equality data.
    simpa [C] using convex_affineFeasibleSet P
  have hnot_primal :
      ¬ ∃ x : Fin n → ℝ,
          x ∈ C ∧
            (∀ i : Fin 1, fStrict i x < (0 : EReal)) ∧
              (∀ j : Fin (Fintype.card J), fAffine j x ≤ 0) := by
    intro hprimal
    rcases hprimal with ⟨x, hxC, hxStrict, _hxAffine⟩
    have hnot_selected :
        ¬ ∃ y : Fin n → ℝ,
            y ∈ affineFeasibleSet P ∧
              nonaffineSupportExtension P v t alpha y <
                (0 : EReal) := by
      -- The selected-slice support inequality already forbids the strict branch from being
      -- negative anywhere on the absorbed slice.
      exact
        not_exists_mem_affineFeasibleSet_neg_support
          P alpha hselected_support
    apply hnot_selected
    refine ⟨x, ?_, ?_⟩
    · simpa [C] using hxC
    · simpa [fStrict] using hxStrict 0
  have hAlt :=
    ConvexInequality.xor_mixedFeasible_weightedSum
      C hC_convex fStrict hfStrict hdomStrict fAffine hAffine hFeasRi_selected
  rw [xor_def] at hAlt
  rcases hAlt with hprimal | hdual
  · exact False.elim (hnot_primal hprimal.1)
  · rcases hdual.1 with
      ⟨lamStrict, lamAffine, hlamStrictNonneg, hlamAffineNonneg, hStrictNonzero, hmargin⟩
    let μ : ℝ := lamStrict 0
    let beta : {i : Fin r // i ∉ P.nonaffineInequalityIndices} → ℝ :=
      fun i => lamAffine (eJ (Sum.inl i))
    let etaPos : Fin (m - r) → ℝ := fun j => lamAffine (eJ (Sum.inr (Sum.inl j)))
    let etaNeg : Fin (m - r) → ℝ := fun j => lamAffine (eJ (Sum.inr (Sum.inr j)))
    have hμ_ne : μ ≠ 0 := by
      rcases hStrictNonzero with ⟨i, hi⟩
      fin_cases i
      simpa [μ] using hi
    have hμ_pos : 0 < μ := by
      exact lt_of_le_of_ne (hlamStrictNonneg 0) (by simpa [eq_comm, μ] using hμ_ne)
    have hbeta_nonneg :
        ∀ i : {i : Fin r // i ∉ P.nonaffineInequalityIndices}, 0 ≤ beta i := by
      intro i
      simpa [beta] using hlamAffineNonneg (eJ (Sum.inl i))
    have hetaPos_nonneg : ∀ j : Fin (m - r), 0 ≤ etaPos j := by
      intro j
      simpa [etaPos] using hlamAffineNonneg (eJ (Sum.inr (Sum.inl j)))
    have hetaNeg_nonneg : ∀ j : Fin (m - r), 0 ≤ etaNeg j := by
      intro j
      simpa [etaNeg] using hlamAffineNonneg (eJ (Sum.inr (Sum.inr j)))
    have hselected_margin :
        ∀ x : Fin n → ℝ, x ∈ C →
          0 ≤ μ * nonaffineSupportExpression P v t alpha x +
            ∑ u : J,
              match u with
              | Sum.inl i =>
                  beta i * affineInequalityRepresentative P i x
              | Sum.inr (Sum.inl q) =>
                  etaPos q * equalityConstraintRepresentative P q x
              | Sum.inr (Sum.inr q) =>
                  etaNeg q * (-equalityConstraintRepresentative P q x) := by
      intro x hxC
      have hxSelected : x ∈ affineFeasibleSet P := by
        simpa [C] using hxC
      have hxConstraint : x ∈ P.constraintSet := hxSelected.1
      let affineRealTerm : J → ℝ := fun u =>
        match u with
        | Sum.inl i =>
            beta i * affineInequalityRepresentative P i x
        | Sum.inr (Sum.inl q) =>
            etaPos q * equalityConstraintRepresentative P q x
        | Sum.inr (Sum.inr q) =>
            etaNeg q * (-equalityConstraintRepresentative P q x)
      have hstrictSum :
          (∑ i : Fin 1, ((lamStrict i : ℝ) : EReal) * fStrict i x) =
            (((μ * nonaffineSupportExpression P v t alpha x : ℝ)) : EReal) := by
        -- The single strict multiplier scales the selected-support branch on the selected slice.
        simp [fStrict, μ, nonaffineSupportExtension,
          extendRealByTop, hxConstraint, EReal.coe_mul]
      have hAffineSum :
          (∑ j : Fin (Fintype.card J), ((lamAffine j : ℝ) : EReal) * ((fAffine j x : ℝ) : EReal)) =
            ((((∑ u : J, affineRealTerm u : ℝ) : ℝ) : EReal)) := by
        have hToJ :
            (∑ j : Fin (Fintype.card J), ((lamAffine j : ℝ) : EReal) * ((fAffine j x : ℝ) : EReal)) =
              ∑ u : J, (((affineRealTerm u : ℝ) : EReal)) := by
          refine Fintype.sum_equiv eJ.symm
            (fun j : Fin (Fintype.card J) => ((lamAffine j : ℝ) : EReal) * ((fAffine j x : ℝ) : EReal))
            (fun u : J => (((affineRealTerm u : ℝ) : EReal))) ?_
          intro j
          cases hj : eJ.symm j with
          | inl i =>
              have hj_eq : j = eJ (Sum.inl i) := by
                apply_fun eJ at hj
                simpa using hj
              simp [affineRealTerm, fAffine, beta,
                affineFeasibilityFamily, hj_eq, EReal.coe_mul]
          | inr s =>
              cases s with
              | inl q =>
                  have hj_eq : j = eJ (Sum.inr (Sum.inl q)) := by
                    apply_fun eJ at hj
                    simpa using hj
                  simp [affineRealTerm, fAffine, etaPos,
                    affineFeasibilityFamily, hj_eq, EReal.coe_mul]
              | inr q =>
                  have hj_eq : j = eJ (Sum.inr (Sum.inr q)) := by
                    apply_fun eJ at hj
                    simpa using hj
                  simp [affineRealTerm, fAffine, etaNeg,
                    affineFeasibilityFamily, hj_eq, EReal.coe_mul]
        calc
          (∑ j : Fin (Fintype.card J), ((lamAffine j : ℝ) : EReal) * ((fAffine j x : ℝ) : EReal)) =
              ∑ u : J, (((affineRealTerm u : ℝ) : EReal)) := hToJ
          _ = ((((∑ u : J, affineRealTerm u : ℝ) : ℝ) : EReal)) := by
                symm
                exact ereal_coe_sum (Finset.univ : Finset J) affineRealTerm
      have hmarginE :
          (0 : EReal) ≤
            (((μ * nonaffineSupportExpression P v t alpha x : ℝ)) : EReal) +
              ((((∑ u : J, affineRealTerm u : ℝ) : ℝ) : EReal)) := by
        calc
          (0 : EReal) ≤
              (∑ i : Fin 1, ((lamStrict i : ℝ) : EReal) * fStrict i x) +
                ∑ j : Fin (Fintype.card J), ((lamAffine j : ℝ) : EReal) * ((fAffine j x : ℝ) : EReal) :=
            hmargin x hxC
          _ =
              (((μ * nonaffineSupportExpression P v t alpha x : ℝ)) : EReal) +
                ((((∑ u : J, affineRealTerm u : ℝ) : ℝ) : EReal)) := by
                  rw [hstrictSum, hAffineSum]
      have hmarginReal :
          0 ≤ μ * nonaffineSupportExpression P v t alpha x +
            ∑ u : J, affineRealTerm u := by
        have hmarginRealE :
            (0 : EReal) ≤
              (((μ * nonaffineSupportExpression P v t alpha x +
                ∑ u : J, affineRealTerm u : ℝ) : ℝ) : EReal) := by
          simpa using hmarginE
        exact_mod_cast hmarginRealE
      exact hmarginReal
    refine ⟨μ, beta, etaPos, etaNeg, hμ_pos, hbeta_nonneg, hetaPos_nonneg, hetaNeg_nonneg, ?_⟩
    intro x hxSelected
    let affineRealTerm : J → ℝ := fun u =>
      match u with
      | Sum.inl i =>
          beta i * affineInequalityRepresentative P i x
      | Sum.inr (Sum.inl q) =>
          etaPos q * equalityConstraintRepresentative P q x
      | Sum.inr (Sum.inr q) =>
          etaNeg q * (-equalityConstraintRepresentative P q x)
    have hAffineRealSplit :
        (∑ u : J, affineRealTerm u) =
          (∑ i : {i : Fin r // i ∉ P.nonaffineInequalityIndices},
            beta i * affineInequalityRepresentative P i x) +
            (∑ q : Fin (m - r),
              etaPos q * equalityConstraintRepresentative P q x) +
              ∑ q : Fin (m - r),
                etaNeg q * (-equalityConstraintRepresentative P q x) := by
      -- Split the auxiliary sum back into the affine-inequality and two equality directions.
      calc
        (∑ u : J, affineRealTerm u) =
            (∑ i : {i : Fin r // i ∉ P.nonaffineInequalityIndices}, affineRealTerm (Sum.inl i)) +
              ∑ s : Sum (Fin (m - r)) (Fin (m - r)), affineRealTerm (Sum.inr s) := by
                have hsum :
                    (∑ z : Sum {i : Fin r // i ∉ P.nonaffineInequalityIndices}
                      (Sum (Fin (m - r)) (Fin (m - r))), affineRealTerm z) =
                      (∑ i : {i : Fin r // i ∉ P.nonaffineInequalityIndices},
                        affineRealTerm (Sum.inl i)) +
                        ∑ s : Sum (Fin (m - r)) (Fin (m - r)), affineRealTerm (Sum.inr s) :=
                  Fintype.sum_sum_type (f := affineRealTerm)
                simpa [J] using hsum
        _ =
            (∑ i : {i : Fin r // i ∉ P.nonaffineInequalityIndices},
              beta i * affineInequalityRepresentative P i x) +
              ((∑ q : Fin (m - r), affineRealTerm (Sum.inr (Sum.inl q))) +
                ∑ q : Fin (m - r), affineRealTerm (Sum.inr (Sum.inr q))) := by
                  congr 1
                  simpa using
                    (Fintype.sum_sum_type
                      (f := fun s : Sum (Fin (m - r)) (Fin (m - r)) =>
                        affineRealTerm (Sum.inr s))
                      (α₁ := Fin (m - r)) (α₂ := Fin (m - r)))
        _ =
            (∑ i : {i : Fin r // i ∉ P.nonaffineInequalityIndices},
              beta i * affineInequalityRepresentative P i x) +
              (∑ q : Fin (m - r),
                etaPos q * equalityConstraintRepresentative P q x) +
                ∑ q : Fin (m - r),
                  etaNeg q * (-equalityConstraintRepresentative P q x) := by
                    simp [affineRealTerm, add_assoc]
    have hLocalMargin :
        0 ≤ μ * nonaffineSupportExpression P v t alpha x +
          ∑ u : J, affineRealTerm u := by
      simpa [C, affineRealTerm] using hselected_margin x hxSelected
    rw [hAffineRealSplit] at hLocalMargin
    simpa [add_assoc] using hLocalMargin

/-- A signed affine-block margin on the affine-feasible slice gives a support inequality on
the same slice in the original constraint coordinates, with nonnegative full inequality weights
and positive objective scale `μ * t`. The equality representatives vanish on the slice. -/
lemma exists_fullScaledSupport_of_affineSliceMargin
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) {v t : ℝ}
    [Fintype {i : Fin r // i ∈ P.nonaffineInequalityIndices}]
    [Fintype {i : Fin r // i ∉ P.nonaffineInequalityIndices}]
    (ht_pos : 0 < t)
    (alpha : {i : Fin r // i ∈ P.nonaffineInequalityIndices} → ℝ)
    (halpha_nonneg :
      ∀ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices}, 0 ≤ alpha i)
    (μ : ℝ)
    (beta : {i : Fin r // i ∉ P.nonaffineInequalityIndices} → ℝ)
    (etaPos etaNeg : Fin (m - r) → ℝ)
    (hμ_pos : 0 < μ)
    (hbeta_nonneg :
      ∀ i : {i : Fin r // i ∉ P.nonaffineInequalityIndices}, 0 ≤ beta i)
    (hselected_margin :
      ∀ x : Fin n → ℝ,
        x ∈ affineFeasibleSet P →
          0 ≤ μ * nonaffineSupportExpression P v t alpha x +
            (∑ i : {i : Fin r // i ∉ P.nonaffineInequalityIndices},
              beta i * affineInequalityRepresentative P i x) +
            (∑ q : Fin (m - r),
              etaPos q * equalityConstraintRepresentative P q x) +
            ∑ q : Fin (m - r),
              etaNeg q * (-equalityConstraintRepresentative P q x)) :
    ∃ alphaFull : Fin r → ℝ,
      ∃ eta : Fin (m - r) → ℝ,
        0 < μ * t ∧
          (∀ i : Fin r, 0 ≤ alphaFull i) ∧
            (∀ x : Fin n → ℝ,
              x ∈ affineFeasibleSet P →
                0 ≤ μ * t * (P.objective x - v) +
                  (∑ i : Fin r, alphaFull i * P.inequalityConstraint i x) +
                    ∑ j : Fin (m - r), eta j * P.equalityConstraint j x) := by
  classical
  let A : Type := {i : Fin r // i ∉ P.nonaffineInequalityIndices}
  let eta : Fin (m - r) → ℝ := fun _ => 0
  let alphaFull : Fin r → ℝ := fun i =>
    if hi : i ∈ P.nonaffineInequalityIndices then μ * alpha ⟨i, hi⟩ else beta ⟨i, hi⟩
  have halphaFull_nonneg : ∀ i : Fin r, 0 ≤ alphaFull i := by
    intro i
    by_cases hi : i ∈ P.nonaffineInequalityIndices
    · -- On the nonaffine block, positivity comes from scaling the original selected-support
      -- coefficients by the positive strict multiplier.
      simp [alphaFull, hi, halpha_nonneg, hμ_pos.le, mul_nonneg]
    · -- On the affine block, the mixed-alternative multiplier already supplies nonnegativity.
      simp [alphaFull, hi, hbeta_nonneg]
  refine ⟨alphaFull, eta, mul_pos hμ_pos ht_pos, halphaFull_nonneg, ?_⟩
  intro x hxSelected
  have hxC : x ∈ P.constraintSet := hxSelected.1
  have hEqPosZero :
      (∑ q : Fin (m - r),
        etaPos q * equalityConstraintRepresentative P q x) = 0 := by
    -- The selected slice already enforces the equality representatives to vanish.
    refine Finset.sum_eq_zero ?_
    intro q hq
    simp [hxSelected.2.2 q]
  have hEqNegZero :
      (∑ q : Fin (m - r),
        etaNeg q * (-equalityConstraintRepresentative P q x)) = 0 := by
    -- The same vanishing argument removes the negative equality branch as well.
    refine Finset.sum_eq_zero ?_
    intro q hq
    simp [hxSelected.2.2 q]
  have hLocalSelected :
      0 ≤ μ * nonaffineSupportExpression P v t alpha x +
        ∑ i : A, beta i * affineInequalityRepresentative P i x := by
    -- On the selected slice, the equality terms vanish, so only the strict branch and the affine
    -- weak-inequality block remain.
    have hLocalRaw := hselected_margin x hxSelected
    rw [hEqPosZero, hEqNegZero, add_assoc, add_zero, add_zero] at hLocalRaw
    simpa [A] using hLocalRaw
  have hAffineRepSum :
      (∑ i : A, beta i * affineInequalityRepresentative P i x) =
        ∑ i : A, beta i * P.inequalityConstraint i.1 x := by
    -- Inside `P.constraintSet`, the chosen affine representatives agree with the original
    -- affine inequality data.
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [← affineInequalityRepresentative_eqOn P i hxC]
  have hWithOriginalData :
      0 ≤ μ * nonaffineSupportExpression P v t alpha x +
        ∑ i : A, beta i * P.inequalityConstraint i.1 x := by
    rw [hAffineRepSum] at hLocalSelected
    exact hLocalSelected
  have hselectedExpanded :
      μ * nonaffineSupportExpression P v t alpha x +
        ∑ i : A, beta i * P.inequalityConstraint i.1 x =
          μ * t * (P.objective x - v) +
            (∑ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices},
              (μ * alpha i) * P.inequalityConstraint i.1 x) +
            ∑ i : A, beta i * P.inequalityConstraint i.1 x := by
    -- Expand the selected support expression so the nonaffine and affine inequality blocks are
    -- visible with the original program data.
    rw [nonaffineSupportExpression, mul_add, Finset.mul_sum]
    have hObj :
        μ * (t * (P.objective x - v)) = μ * t * (P.objective x - v) := by
      ring
    have hScaledSum :
        (∑ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices},
          μ * (alpha i * P.inequalityConstraint i.1 x)) =
            ∑ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices},
              (μ * alpha i) * P.inequalityConstraint i.1 x := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      ring
    rw [hObj]
    rw [hScaledSum]
  have hnonaffineFilter :
      (∑ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices},
        (μ * alpha i) * P.inequalityConstraint i.1 x) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin r => i ∈ P.nonaffineInequalityIndices),
            alphaFull i * P.inequalityConstraint i x := by
    -- Rewrite the nonaffine subtype sum as the filtered ambient inequality sum.
    calc
      (∑ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices},
          (μ * alpha i) * P.inequalityConstraint i.1 x) =
          ∑ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices},
            alphaFull i.1 * P.inequalityConstraint i.1 x := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              have hi_mem : i.1 ∈ P.nonaffineInequalityIndices := i.2
              simp [alphaFull, hi_mem]
      _ =
          ∑ i ∈ Finset.subtype (fun i : Fin r => i ∈ P.nonaffineInequalityIndices)
            (Finset.univ : Finset (Fin r)),
            alphaFull i.1 * P.inequalityConstraint i.1 x := by
              simp
      _ =
          ∑ i ∈ Finset.univ.filter (fun i : Fin r => i ∈ P.nonaffineInequalityIndices),
            alphaFull i * P.inequalityConstraint i x := by
              exact
                (Finset.sum_subtype_eq_sum_filter
                  (s := (Finset.univ : Finset (Fin r)))
                  (p := fun i : Fin r => i ∈ P.nonaffineInequalityIndices)
                  (f := fun i : Fin r => alphaFull i * P.inequalityConstraint i x))
  have hAffineFilter :
      (∑ i : A, beta i * P.inequalityConstraint i.1 x) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin r => i ∉ P.nonaffineInequalityIndices),
          alphaFull i * P.inequalityConstraint i x := by
    -- Rewrite the affine subtype sum as the complementary filtered ambient inequality sum.
    calc
      (∑ i : A, beta i * P.inequalityConstraint i.1 x) =
          ∑ i : A, alphaFull i.1 * P.inequalityConstraint i.1 x := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            have hi_not : i.1 ∉ P.nonaffineInequalityIndices := i.2
            simp [alphaFull, hi_not]
      _ =
          ∑ i ∈ Finset.subtype (fun i : Fin r => i ∉ P.nonaffineInequalityIndices)
            (Finset.univ : Finset (Fin r)),
            alphaFull i.1 * P.inequalityConstraint i.1 x := by
              simpa [A]
      _ =
          ∑ i ∈ Finset.univ.filter (fun i : Fin r => i ∉ P.nonaffineInequalityIndices),
            alphaFull i * P.inequalityConstraint i x := by
              exact
                (Finset.sum_subtype_eq_sum_filter
                  (s := (Finset.univ : Finset (Fin r)))
                  (p := fun i : Fin r => i ∉ P.nonaffineInequalityIndices)
                  (f := fun i : Fin r => alphaFull i * P.inequalityConstraint i x))
  have hineqSplit :
      (∑ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices},
        (μ * alpha i) * P.inequalityConstraint i.1 x) +
        ∑ i : A, beta i * P.inequalityConstraint i.1 x =
          ∑ i : Fin r, alphaFull i * P.inequalityConstraint i x := by
    -- The nonaffine and affine filtered sums partition the full inequality block.
    calc
      (∑ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices},
          (μ * alpha i) * P.inequalityConstraint i.1 x) +
          ∑ i : A, beta i * P.inequalityConstraint i.1 x
        =
          (∑ i ∈ Finset.univ.filter (fun i : Fin r => i ∈ P.nonaffineInequalityIndices),
            alphaFull i * P.inequalityConstraint i x) +
            ∑ i ∈ Finset.univ.filter (fun i : Fin r => i ∉ P.nonaffineInequalityIndices),
              alphaFull i * P.inequalityConstraint i x := by
                rw [hnonaffineFilter, hAffineFilter]
      _ = ∑ i : Fin r, alphaFull i * P.inequalityConstraint i x := by
            simpa using
              (Finset.sum_filter_add_sum_filter_not
                (s := (Finset.univ : Finset (Fin r)))
                (p := fun i : Fin r => i ∈ P.nonaffineInequalityIndices)
                (f := fun i : Fin r => alphaFull i * P.inequalityConstraint i x))
  have hglobalSelected :
      0 ≤ μ * t * (P.objective x - v) +
        ∑ i : Fin r, alphaFull i * P.inequalityConstraint i x := by
    have hExpandedData :
        0 ≤ μ * t * (P.objective x - v) +
          (∑ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices},
            (μ * alpha i) * P.inequalityConstraint i.1 x) +
          ∑ i : A, beta i * P.inequalityConstraint i.1 x := by
      rwa [hselectedExpanded] at hWithOriginalData
    -- The selected-slice support inequality now has the exact full-inequality form needed later.
    calc
      0 ≤ μ * t * (P.objective x - v) +
          (∑ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices},
            (μ * alpha i) * P.inequalityConstraint i.1 x) +
          ∑ i : A, beta i * P.inequalityConstraint i.1 x := hExpandedData
      _ = μ * t * (P.objective x - v) +
            ((∑ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices},
              (μ * alpha i) * P.inequalityConstraint i.1 x) +
              ∑ i : A, beta i * P.inequalityConstraint i.1 x) := by
            simp [add_assoc]
      _ = μ * t * (P.objective x - v) +
            ∑ i : Fin r, alphaFull i * P.inequalityConstraint i x := by
            rw [hineqSplit]
  -- The selected-slice certificate uses no equality term, so we keep the equality block at `0`.
  simpa [eta] using hglobalSelected

end BookOrdinaryConvexProgram
