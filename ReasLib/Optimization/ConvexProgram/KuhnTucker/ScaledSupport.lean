/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.ConvexProgram.KuhnTucker
public import ReasLib.Optimization.ConvexProgram.Perturbation
public import ReasLib.Optimization.ConvexProgram.SaddlePoint
public import ReasLib.Optimization.ConvexProgram.AffineFeasibility

import ReasLib.Analysis.Convex.MixedInequalityAlternative
import ReasLib.Data.EReal.FiniteSum
import ReasLib.Optimization.ConvexProgram.SelectedSupport
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Kuhn–Tucker multipliers from scaled support

Dividing a supporting inequality by its positive objective weight gives
nonnegative inequality multipliers and a Kuhn–Tucker objective bounded below
by the primal value on the whole constraint set. A theorem of alternatives
extends support from the affine-feasible slice by adding the affine inequality
and equality coefficients.

If the optimal value is above negative infinity and a feasible point in the
relative interior of the constraint set satisfies all nonaffine inequalities
strictly, the primal value is finite and a Kuhn–Tucker vector exists. Its
negative supports the perturbation function at zero. The module also treats
the cases of strict inequality-only feasibility and affine constraints, and
characterizes primal optimality by a Lagrangian saddle point or by the
Kuhn–Tucker point conditions.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 28.
-/

public section

open scoped BigOperators

namespace BookOrdinaryConvexProgram

/-- Dividing the inequality and equality coefficients by a positive scale preserves
nonnegativity of the inequality coordinates of the combined multiplier. -/
lemma scaledMultiplier_inequality_nonneg
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) {s : ℝ}
    (alphaFull : Fin r → ℝ) (eta : Fin (m - r) → ℝ)
    (hs_pos : 0 < s)
    (halphaFull_nonneg : ∀ i : Fin r, 0 ≤ alphaFull i) :
    let lambda : Fin m → ℝ :=
      (Fin.append (fun i : Fin r => alphaFull i / s) (fun j : Fin (m - r) => eta j / s)) ∘
        Fin.cast (Nat.add_sub_of_le P.inequalityCount_le_constraintCount).symm
    ∀ i : Fin r, 0 ≤ P.inequalityMultipliers lambda i := by
  intro lambda i
  have hs_nonneg : 0 ≤ s := le_of_lt hs_pos
  -- The first `r` coordinates of the canonical multiplier are exactly `alphaFull i / s`.
  simpa [BookOrdinaryConvexProgram.inequalityMultipliers, lambda] using
    div_nonneg (halphaFull_nonneg i) hs_nonneg

variable {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r)

/-- Divide by the positive objective weight to obtain a Kuhn–Tucker multiplier lower bound. -/
lemma exists_multiplierLowerBound_of_scaledSupport
    {v t : ℝ}
    (hoptimal : P.optimalValue = (v : EReal))
    (ht_pos : 0 < t)
    (alpha : Fin r → ℝ) (eta : Fin (m - r) → ℝ)
    (halpha_nonneg : ∀ i : Fin r, 0 ≤ alpha i)
    (hglobal :
      ∀ x : Fin n → ℝ, x ∈ P.constraintSet →
        0 ≤ t * (P.objective x - v) +
          (∑ i : Fin r, alpha i * P.inequalityConstraint i x) +
            ∑ j : Fin (m - r), eta j * P.equalityConstraint j x) :
    ∃ lambda : Fin m → ℝ,
      P.optimalValue = (v : EReal) ∧
        (∀ i : Fin r, 0 ≤ P.inequalityMultipliers lambda i) ∧
          (∀ x : Fin n → ℝ, x ∈ P.constraintSet → v ≤ P.kuhnTuckerObjective lambda x) := by
  let lambda : Fin m → ℝ :=
    (Fin.append (fun i : Fin r ↦ alpha i / t) (fun j : Fin (m - r) ↦ eta j / t)) ∘
      Fin.cast (Nat.add_sub_of_le P.inequalityCount_le_constraintCount).symm
  have hineqCoeff :
      ∀ i : Fin r, P.inequalityMultipliers lambda i = alpha i / t := by
    intro i
    -- The first `r` coordinates of `lambda` are exactly the normalized inequality coefficients.
    simp [BookOrdinaryConvexProgram.inequalityMultipliers, lambda]
  have heqCoeff :
      ∀ j : Fin (m - r), P.equalityMultipliers lambda j = eta j / t := by
    intro j
    -- The remaining coordinates of `lambda` are exactly the normalized equality coefficients.
    simp [BookOrdinaryConvexProgram.equalityMultipliers, lambda]
  have hlambda_nonneg :
      ∀ i : Fin r, 0 ≤ P.inequalityMultipliers lambda i :=
    scaledMultiplier_inequality_nonneg P alpha eta ht_pos halpha_nonneg
  refine ⟨lambda, hoptimal, hlambda_nonneg, ?_⟩
  intro x hx
  have hineq_scaled :
      t * (∑ i : Fin r, (alpha i / t) * P.inequalityConstraint i x) =
        ∑ i : Fin r, alpha i * P.inequalityConstraint i x := by
    -- Clearing the positive denominator recovers the original inequality-coefficient sum.
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    field_simp [ht_ne]
  have heq_scaled :
      t * (∑ j : Fin (m - r), (eta j / t) * P.equalityConstraint j x) =
        ∑ j : Fin (m - r), eta j * P.equalityConstraint j x := by
    -- The same denominator-clearing step works for the equality block.
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    field_simp [ht_ne]
  have hscaled :
      0 ≤ t * (P.kuhnTuckerObjective lambda x - v) := by
    -- Rewrite the scaled Kuhn--Tucker gap into the supplied supporting inequality.
    calc
      0 ≤ t * (P.objective x - v) +
            (∑ i : Fin r, alpha i * P.inequalityConstraint i x) +
              ∑ j : Fin (m - r), eta j * P.equalityConstraint j x :=
        hglobal x hx
      _ = t * (P.kuhnTuckerObjective lambda x - v) := by
        calc
          t * (P.objective x - v) +
              (∑ i : Fin r, alpha i * P.inequalityConstraint i x) +
                ∑ j : Fin (m - r), eta j * P.equalityConstraint j x
            = t * (P.objective x - v) +
                t * (∑ i : Fin r,
                  P.inequalityMultipliers lambda i * P.inequalityConstraint i x) +
                  t * (∑ j : Fin (m - r),
                    P.equalityMultipliers lambda j * P.equalityConstraint j x) := by
                  simp [hineqCoeff, heqCoeff]
                  rw [hineq_scaled, heq_scaled]
          _ = t * (P.kuhnTuckerObjective lambda x - v) := by
                unfold BookOrdinaryConvexProgram.kuhnTuckerObjective
                ring
  have hgap_nonneg : 0 ≤ P.kuhnTuckerObjective lambda x - v :=
    (mul_nonneg_iff_of_pos_left ht_pos).1 hscaled
  -- A nonnegative Kuhn--Tucker gap is exactly the claimed lower bound by `v`.
  linarith

/-- Positive scaled support at a real optimal value on the affine-feasible slice gives a
Kuhn–Tucker multiplier with nonnegative inequality coordinates and a lower bound on the
whole constraint set, provided a point in its relative interior satisfies the affine
inequalities and equalities. -/
lemma exists_multiplierLowerBound_of_affineFeasibleSet_support
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) {v t : ℝ}
    [Fintype {i : Fin r // i ∈ P.nonaffineInequalityIndices}]
    (hoptimal : P.optimalValue = (v : EReal))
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
    (hri_affine_feasible :
      ∃ x : Fin n → ℝ,
        x ∈ euclideanRelativeInterior_fin n P.constraintSet ∧
          (∀ i : {i : Fin r // i ∉ P.nonaffineInequalityIndices},
            affineInequalityRepresentative P i x ≤ 0) ∧
            (∀ j : Fin (m - r),
              equalityConstraintRepresentative P j x = 0)) :
    ∃ lambda : Fin m → ℝ,
      P.optimalValue = (v : EReal) ∧
        (∀ i : Fin r, 0 ≤ P.inequalityMultipliers lambda i) ∧
          (∀ x : Fin n → ℝ, x ∈ P.constraintSet → v ≤ P.kuhnTuckerObjective lambda x) := by
  classical
  let A : Type := {i : Fin r // i ∉ P.nonaffineInequalityIndices}
  let J : Type := Sum A (Sum (Fin (m - r)) (Fin (m - r)))
  let eJ : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let fStrict : Fin 1 → (Fin n → ℝ) → EReal :=
    fun _ => nonaffineSupportExtension P v t alpha
  let fAffine : Fin (Fintype.card J) → (Fin n → ℝ) → ℝ :=
    fun k x =>
      match eJ.symm k with
      | Sum.inl i => affineInequalityRepresentative P i x
      | Sum.inr (Sum.inl j) => equalityConstraintRepresentative P j x
      | Sum.inr (Sum.inr j) => -equalityConstraintRepresentative P j x
  rcases hri_affine_feasible with ⟨x0, hx0ri, hAffine0, hEq0⟩
  have hx0C : x0 ∈ P.constraintSet :=
    intrinsicInterior_subset
      (euclideanRelativeInterior_fin_eq_intrinsicInterior n P.constraintSet ▸ hx0ri)
  have hconstraint_nonempty : P.constraintSet.Nonempty := ⟨x0, hx0C⟩
  have hfStrict :
      ∀ i : Fin 1,
        ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) (fStrict i) := by
    intro i
    fin_cases i
    -- The selected support branch is proper convex after indicator extension to `ℝ^n`.
    simpa [fStrict] using
      proper_nonaffineSupportExtension
        P alpha hconstraint_nonempty (le_of_lt ht_pos) halpha_nonneg
  have hdomStrict :
      ∀ i : Fin 1,
        euclideanRelativeInterior_fin n P.constraintSet ⊆
          effectiveDomain (Set.univ : Set (Fin n → ℝ)) (fStrict i) := by
    intro i x hxri
    fin_cases i
    have hxC : x ∈ P.constraintSet :=
      intrinsicInterior_subset
        (euclideanRelativeInterior_fin_eq_intrinsicInterior n P.constraintSet ▸ hxri)
    -- Points of `ri P.constraintSet` stay in `P.constraintSet`, so the indicator extension is
    -- finite there.
    change
      ∃ μ, (x, μ) ∈ epigraph (S := (Set.univ : Set (Fin n → ℝ)))
        (nonaffineSupportExtension P v t alpha)
    refine ⟨nonaffineSupportExpression P v t alpha x, ?_⟩
    refine
      (mem_epigraph_univ_iff
        (f := nonaffineSupportExtension P v t alpha)).2 ?_
    simp [nonaffineSupportExtension,
      extendRealByTop, hxC]
  have hAffine :
      ∀ j : Fin (Fintype.card J), ∃ g : (Fin n → ℝ) →ᵃ[ℝ] ℝ, fAffine j = g := by
    intro j
    cases hj : eJ.symm j with
    | inl i =>
        refine ⟨affineInequalityRepresentative P i, ?_⟩
        ext x
        simp [fAffine, hj]
    | inr s =>
        cases s with
        | inl q =>
            refine ⟨equalityConstraintRepresentative P q, ?_⟩
            ext x
            simp [fAffine, hj]
        | inr q =>
            refine ⟨-equalityConstraintRepresentative P q, ?_⟩
            ext x
            simp [fAffine, hj]
  have hFeasRi :
      ∃ x, x ∈ euclideanRelativeInterior_fin n P.constraintSet ∧
        ∀ j : Fin (Fintype.card J), fAffine j x ≤ 0 := by
    refine ⟨x0, hx0ri, ?_⟩
    intro j
    cases hj : eJ.symm j with
    | inl i =>
        -- The affine weak inequalities are part of the assumed `ri` witness.
        simpa [fAffine, hj] using hAffine0 i
    | inr s =>
        cases s with
        | inl q =>
            -- The equality block contributes both `g ≤ 0` and `-g ≤ 0`.
            simpa [fAffine, hj, hEq0 q]
        | inr q =>
            simpa [fAffine, hj, hEq0 q]
  have hnot_primal :
      ¬ ∃ x, x ∈ P.constraintSet ∧
          (∀ i : Fin 1, fStrict i x < (0 : EReal)) ∧
            (∀ j : Fin (Fintype.card J), fAffine j x ≤ 0) := by
    intro hprimal
    rcases hprimal with ⟨x, hxC, hxStrict, hxAffine⟩
    have hfamily_not_primal :
        ¬ ∃ y : Fin n → ℝ,
            nonaffineSupportExtension P v t alpha y <
                (0 : EReal) ∧
              (∀ i : {i : Fin r // i ∉ P.nonaffineInequalityIndices},
                affineInequalityRepresentative P i y ≤ 0) ∧
                (∀ j : Fin (m - r),
                  equalityConstraintRepresentative P j y = 0) := by
      -- The affine-slice support bound rules out simultaneous strict negativity and affine feasibility.
      exact
        not_exists_neg_support_with_affine_constraints
          P alpha hselected_support
    apply hfamily_not_primal
    refine ⟨x, ?_, ?_, ?_⟩
    · -- On `P.constraintSet`, the strict family is exactly the selected support indicator branch.
      simpa [fStrict, nonaffineSupportExtension,
        extendRealByTop, hxC] using hxStrict 0
    · intro i
      have hAffine_i : fAffine (eJ (Sum.inl i)) x ≤ 0 := hxAffine (eJ (Sum.inl i))
      simpa [fAffine] using hAffine_i
    · intro j
      have hEqLe : fAffine (eJ (Sum.inr (Sum.inl j))) x ≤ 0 :=
        hxAffine (eJ (Sum.inr (Sum.inl j)))
      have hNegEqLe : fAffine (eJ (Sum.inr (Sum.inr j))) x ≤ 0 :=
        hxAffine (eJ (Sum.inr (Sum.inr j)))
      have hEqRep_le :
          equalityConstraintRepresentative P j x ≤ 0 := by
        simpa [fAffine] using hEqLe
      have hEqRep_ge :
          0 ≤ equalityConstraintRepresentative P j x := by
        have hneg_nonpos :
            -equalityConstraintRepresentative P j x ≤ 0 := by
          simpa [fAffine] using hNegEqLe
        linarith
      exact le_antisymm hEqRep_le hEqRep_ge
  have hAlt :=
    ConvexInequality.xor_mixedFeasible_weightedSum
      P.constraintSet P.convex_constraintSet
      fStrict hfStrict hdomStrict fAffine hAffine hFeasRi
  rw [xor_def] at hAlt
  rcases hAlt with hprimal | hdual
  · exact False.elim (hnot_primal hprimal.1)
  · rcases hdual.1 with
      ⟨lamStrict, lamAffine, hlamStrictNonneg, hlamAffineNonneg, hStrictNonzero, hmargin⟩
    let μ : ℝ := lamStrict 0
    let beta : A → ℝ := fun i => lamAffine (eJ (Sum.inl i))
    let etaPos : Fin (m - r) → ℝ := fun j => lamAffine (eJ (Sum.inr (Sum.inl j)))
    let etaNeg : Fin (m - r) → ℝ := fun j => lamAffine (eJ (Sum.inr (Sum.inr j)))
    have hμ_ne : μ ≠ 0 := by
      rcases hStrictNonzero with ⟨i, hi⟩
      fin_cases i
      simpa [μ] using hi
    have hμ_pos : 0 < μ := lt_of_le_of_ne (hlamStrictNonneg 0) (by simpa [eq_comm, μ] using hμ_ne)
    let eta : Fin (m - r) → ℝ := fun j => etaPos j - etaNeg j
    let alphaFull : Fin r → ℝ := fun i =>
      if hi : i ∈ P.nonaffineInequalityIndices then μ * alpha ⟨i, hi⟩ else beta ⟨i, hi⟩
    have halphaFull_nonneg : ∀ i : Fin r, 0 ≤ alphaFull i := by
      intro i
      by_cases hi : i ∈ P.nonaffineInequalityIndices
      · -- The nonaffine coefficients are the old ones scaled by the positive strict weight.
        simp [alphaFull, hi, halpha_nonneg, hμ_pos.le, mul_nonneg]
      · -- The affine weak coefficients come directly from the mixed-alternative multiplier.
        simp [alphaFull, hi, beta, hlamAffineNonneg]
    have hglobal :
        ∀ x : Fin n → ℝ, x ∈ P.constraintSet →
          0 ≤ μ * t * (P.objective x - v) +
            (∑ i : Fin r, alphaFull i * P.inequalityConstraint i x) +
              ∑ j : Fin (m - r), eta j * P.equalityConstraint j x := by
      intro x hxC
      let affineRealTerm : J → ℝ := fun u =>
        match u with
        | Sum.inl i => beta i * affineInequalityRepresentative P i x
        | Sum.inr (Sum.inl j) =>
            etaPos j * equalityConstraintRepresentative P j x
        | Sum.inr (Sum.inr j) =>
            etaNeg j * (-equalityConstraintRepresentative P j x)
      have hstrictSum :
          (∑ i : Fin 1, ((lamStrict i : ℝ) : EReal) * fStrict i x) =
            (((μ * nonaffineSupportExpression P v t alpha x : ℝ)) : EReal) := by
        -- The single strict multiplier scales the selected support branch.
        simp [fStrict, μ, nonaffineSupportExtension,
          extendRealByTop, hxC, EReal.coe_mul]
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
              simp [affineRealTerm, fAffine, beta, hj_eq, EReal.coe_mul]
          | inr s =>
              cases s with
              | inl q =>
                  have hj_eq : j = eJ (Sum.inr (Sum.inl q)) := by
                    apply_fun eJ at hj
                    simpa using hj
                  simp [affineRealTerm, fAffine, etaPos, hj_eq, EReal.coe_mul]
              | inr q =>
                  have hj_eq : j = eJ (Sum.inr (Sum.inr q)) := by
                    apply_fun eJ at hj
                    simpa using hj
                  simp [affineRealTerm, fAffine, etaNeg, hj_eq, EReal.coe_mul]
        calc
          (∑ j : Fin (Fintype.card J), ((lamAffine j : ℝ) : EReal) * ((fAffine j x : ℝ) : EReal)) =
              ∑ u : J, (((affineRealTerm u : ℝ) : EReal)) := hToJ
          _ = ((((∑ u : J, affineRealTerm u : ℝ) : ℝ) : EReal)) := by
                symm
                exact ereal_coe_sum Finset.univ affineRealTerm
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
      have hAffineRealSplit :
          (∑ u : J, affineRealTerm u) =
            (∑ i : A, beta i * affineInequalityRepresentative P i x) +
              (∑ j : Fin (m - r),
                etaPos j * equalityConstraintRepresentative P j x) +
                ∑ j : Fin (m - r),
                  etaNeg j * (-equalityConstraintRepresentative P j x) := by
        -- Split the mixed affine block into affine inequalities and the two equality directions.
        calc
          (∑ u : J, affineRealTerm u) =
              (∑ i : A, affineRealTerm (Sum.inl i)) +
                ∑ s : Sum (Fin (m - r)) (Fin (m - r)), affineRealTerm (Sum.inr s) := by
                simpa [J] using
                  (Fintype.sum_sum_type
                    (f := affineRealTerm) (α := A) (β := Sum (Fin (m - r)) (Fin (m - r))))
          _ =
              (∑ i : A, beta i * affineInequalityRepresentative P i x) +
                ((∑ j : Fin (m - r), affineRealTerm (Sum.inr (Sum.inl j))) +
                  ∑ j : Fin (m - r), affineRealTerm (Sum.inr (Sum.inr j))) := by
                    congr 1
                    simpa using
                      (Fintype.sum_sum_type
                        (f := fun s : Sum (Fin (m - r)) (Fin (m - r)) =>
                          affineRealTerm (Sum.inr s))
                        (α := Fin (m - r)) (β := Fin (m - r)))
          _ =
              (∑ i : A, beta i * affineInequalityRepresentative P i x) +
                (∑ j : Fin (m - r),
                  etaPos j * equalityConstraintRepresentative P j x) +
                  ∑ j : Fin (m - r),
                    etaNeg j * (-equalityConstraintRepresentative P j x) := by
                      simp [affineRealTerm, add_assoc]
      have hWithOriginalData :
          0 ≤ μ * nonaffineSupportExpression P v t alpha x +
            (∑ i : A, beta i * P.inequalityConstraint i.1 x) +
              (∑ j : Fin (m - r), etaPos j * P.equalityConstraint j x) +
                ∑ j : Fin (m - r), etaNeg j * (-P.equalityConstraint j x) := by
        have hConverted :
            0 ≤ μ * nonaffineSupportExpression P v t alpha x +
              ((∑ i : A, beta i * affineInequalityRepresentative P i x) +
                (∑ j : Fin (m - r),
                  etaPos j * equalityConstraintRepresentative P j x) +
                  ∑ j : Fin (m - r),
                    etaNeg j * (-equalityConstraintRepresentative P j x)) := by
          simpa [hAffineRealSplit, add_assoc] using hmarginReal
        have hAffineRepSum :
            (∑ i : A, beta i * affineInequalityRepresentative P i x) =
              ∑ i : A, beta i * P.inequalityConstraint i.1 x := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [← affineInequalityRepresentative_eqOn P i hxC]
        have hEqPosRepSum :
            (∑ j : Fin (m - r),
              etaPos j * equalityConstraintRepresentative P j x) =
                ∑ j : Fin (m - r), etaPos j * P.equalityConstraint j x := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          rw [← equalityConstraintRepresentative_eqOn P j hxC]
        have hEqNegRepSum :
            (∑ j : Fin (m - r),
              etaNeg j * (-equalityConstraintRepresentative P j x)) =
                ∑ j : Fin (m - r), etaNeg j * (-P.equalityConstraint j x) := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          rw [← equalityConstraintRepresentative_eqOn P j hxC]
        -- Replace the chosen affine representatives by the original program data on `C`.
        rw [hAffineRepSum, hEqPosRepSum, hEqNegRepSum] at hConverted
        simpa [add_assoc] using hConverted
      have hselectedExpanded :
          μ * nonaffineSupportExpression P v t alpha x =
            μ * t * (P.objective x - v) +
              ∑ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices},
                (μ * alpha i) * P.inequalityConstraint i.1 x := by
        -- Expand the selected support expression so the affine and nonaffine blocks can be merged.
        rw [nonaffineSupportExpression, mul_add, Finset.mul_sum]
        have hObj :
            μ * (t * (P.objective x - v)) = μ * t * (P.objective x - v) := by
          ring
        rw [hObj]
        refine congrArg (fun s =>
          μ * t * (P.objective x - v) + s) ?_
        refine Finset.sum_congr rfl ?_
        intro i hi
        ring
      have hnonaffineFilter :
          (∑ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices},
            (μ * alpha i) * P.inequalityConstraint i.1 x) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin r => i ∈ P.nonaffineInequalityIndices),
              alphaFull i * P.inequalityConstraint i x := by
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
        calc
          (∑ i : A, beta i * P.inequalityConstraint i.1 x) =
              ∑ i : A, alphaFull i.1 * P.inequalityConstraint i.1 x := by
                refine Finset.sum_congr rfl ?_
                intro i hi
                have hi_not : i.1 ∉ P.nonaffineInequalityIndices := i.2
                simp [alphaFull, hi_not, beta]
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
      have hEqNegRewrite :
          (∑ j : Fin (m - r), etaNeg j * (-P.equalityConstraint j x)) =
            ∑ j : Fin (m - r), (-etaNeg j) * P.equalityConstraint j x := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        ring
      have hEqSplit :
          (∑ j : Fin (m - r), etaPos j * P.equalityConstraint j x) +
            ∑ j : Fin (m - r), etaNeg j * (-P.equalityConstraint j x) =
              ∑ j : Fin (m - r), eta j * P.equalityConstraint j x := by
        rw [hEqNegRewrite, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro j hj
        simp [eta]
        ring
      have hGlobalForm :
          0 ≤ μ * t * (P.objective x - v) +
            ((∑ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices},
                (μ * alpha i) * P.inequalityConstraint i.1 x) +
              ∑ i : A, beta i * P.inequalityConstraint i.1 x) +
              ((∑ j : Fin (m - r), etaPos j * P.equalityConstraint j x) +
                ∑ j : Fin (m - r), etaNeg j * (-P.equalityConstraint j x)) := by
        have hExpandedData :
            0 ≤ μ * t * (P.objective x - v) +
              (∑ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices},
                (μ * alpha i) * P.inequalityConstraint i.1 x) +
                (∑ i : A, beta i * P.inequalityConstraint i.1 x) +
                  (∑ j : Fin (m - r), etaPos j * P.equalityConstraint j x) +
                    ∑ j : Fin (m - r), etaNeg j * (-P.equalityConstraint j x) := by
          rwa [hselectedExpanded] at hWithOriginalData
        have hAssoc :
            μ * t * (P.objective x - v) +
              ((∑ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices},
                  (μ * alpha i) * P.inequalityConstraint i.1 x) +
                ∑ i : A, beta i * P.inequalityConstraint i.1 x) +
                ((∑ j : Fin (m - r), etaPos j * P.equalityConstraint j x) +
                  ∑ j : Fin (m - r), etaNeg j * (-P.equalityConstraint j x)) =
              μ * t * (P.objective x - v) +
                (∑ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices},
                  (μ * alpha i) * P.inequalityConstraint i.1 x) +
                  (∑ i : A, beta i * P.inequalityConstraint i.1 x) +
                    (∑ j : Fin (m - r), etaPos j * P.equalityConstraint j x) +
                      ∑ j : Fin (m - r), etaNeg j * (-P.equalityConstraint j x) := by
          ac_rfl
        rw [hAssoc]
        exact hExpandedData
      calc
        0 ≤ μ * t * (P.objective x - v) +
            ((∑ i : {i : Fin r // i ∈ P.nonaffineInequalityIndices},
                (μ * alpha i) * P.inequalityConstraint i.1 x) +
              ∑ i : A, beta i * P.inequalityConstraint i.1 x) +
              ((∑ j : Fin (m - r), etaPos j * P.equalityConstraint j x) +
                ∑ j : Fin (m - r), etaNeg j * (-P.equalityConstraint j x)) :=
          hGlobalForm
        _ = μ * t * (P.objective x - v) +
              (∑ i : Fin r, alphaFull i * P.inequalityConstraint i x) +
                ∑ j : Fin (m - r), eta j * P.equalityConstraint j x := by
              rw [hineqSplit, hEqSplit]
    -- Divide by the combined positive objective weight to normalize the multiplier.
    exact
      exists_multiplierLowerBound_of_scaledSupport
        P hoptimal (mul_pos hμ_pos ht_pos) alphaFull eta halphaFull_nonneg hglobal

/-- If the optimal value is above negative infinity and a relative interior feasible point
satisfies the nonaffine inequalities strictly, the optimal value is real and there is a
Kuhn–Tucker multiplier with nonnegative inequality coordinates whose objective is bounded
below by that value on the whole constraint set. -/
lemma exists_multiplierLowerBound_of_strict_nonaffine
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r)
    (hoptimal_ne_bot : P.optimalValue ≠ (⊥ : EReal))
    (hstrict_feasible : P.HasStrictFeasiblePointOnNonaffineInequalityIndices) :
    ∃ v : ℝ, ∃ lambda : Fin m → ℝ,
      P.optimalValue = (v : EReal) ∧
        (∀ i : Fin r, 0 ≤ P.inequalityMultipliers lambda i) ∧
          (∀ x : Fin n → ℝ, x ∈ P.constraintSet → v ≤ P.kuhnTuckerObjective lambda x) := by
  classical
  obtain ⟨v, hperturbation⟩ :=
    exists_real_perturbationFunction_zero P hoptimal_ne_bot hstrict_feasible
  have hoptimal : P.optimalValue = (v : EReal) :=
    (perturbationFunction_zero P).symm.trans hperturbation
  refine ⟨v, ?_⟩
  obtain ⟨t, alpha, ht_pos, halpha_nonneg, hselected_support⟩ :=
    exists_positiveScaledSupport_on_affineFeasibleSet P hoptimal hstrict_feasible
  rcases hstrict_feasible with ⟨x0, hx0ri, hx0Feasible, _hstrict0⟩
  rcases hx0Feasible with ⟨hx0C, hineq0, heq0⟩
  have hAffine0 :
      ∀ i : {i : Fin r // i ∉ P.nonaffineInequalityIndices},
        affineInequalityRepresentative P i x0 ≤ 0 := by
    intro i
    have hEq :
        P.inequalityConstraint i.1 x0 =
          affineInequalityRepresentative P i x0 :=
      affineInequalityRepresentative_eqOn P i hx0C
    simpa [← hEq] using hineq0 i.1
  have hEq0 :
      ∀ j : Fin (m - r),
        equalityConstraintRepresentative P j x0 = 0 := by
    intro j
    have hEq :
        P.equalityConstraint j x0 =
          equalityConstraintRepresentative P j x0 :=
      equalityConstraintRepresentative_eqOn P j hx0C
    simpa [← hEq] using heq0 j
  exact
    exists_multiplierLowerBound_of_affineFeasibleSet_support
      P hoptimal ht_pos alpha halpha_nonneg hselected_support ⟨x0, hx0ri, hAffine0, hEq0⟩

/-- Nonnegative inequality multipliers whose weighted objective is bounded below by the
finite primal value on the constraint set form a Kuhn–Tucker vector. -/
lemma isKuhnTuckerVector_of_lowerBound
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ) (v : ℝ)
    (hlambda_nonneg : ∀ i : Fin r, 0 ≤ P.inequalityMultipliers lambda i)
    (hobjective_lower :
      ∀ x : Fin n → ℝ, x ∈ P.constraintSet → v ≤ P.kuhnTuckerObjective lambda x)
    (hoptimal : P.optimalValue = (v : EReal)) :
    P.IsKuhnTuckerVector lambda := by
  -- The lower bound makes `v` a common lower bound for all Kuhn--Tucker objective values on `C`.
  have hsinf_lower :
      (v : EReal) ≤
        sInf ((fun x => ((P.kuhnTuckerObjective lambda x : ℝ) : EReal)) '' P.constraintSet) := by
    refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.2 (hobjective_lower x hx)
  -- On feasible points, the Kuhn--Tucker objective is bounded above by the primal objective.
  have hsinf_upper :
      sInf ((fun x => ((P.kuhnTuckerObjective lambda x : ℝ) : EReal)) '' P.constraintSet) ≤
        P.optimalValue := by
    rw [BookOrdinaryConvexProgram.optimalValue]
    refine le_sInf ?_
    rintro _ ⟨x, hxFeas, rfl⟩
    have hsinf_le_x :
        sInf ((fun y => ((P.kuhnTuckerObjective lambda y : ℝ) : EReal)) '' P.constraintSet) ≤
          ((P.kuhnTuckerObjective lambda x : ℝ) : EReal) := by
      exact sInf_le ⟨x, hxFeas.1, rfl⟩
    have hkuhn_le_obj :
        ((P.kuhnTuckerObjective lambda x : ℝ) : EReal) ≤ ((P.objective x : ℝ) : EReal) := by
      exact_mod_cast
        kuhnTuckerObjective_le_of_feasible
          P lambda hxFeas hlambda_nonneg
    exact le_trans hsinf_le_x hkuhn_le_obj
  -- The two inequalities identify the Kuhn--Tucker infimum with `v = P.optimalValue`.
  have hsinf_eq_v :
      sInf ((fun x => ((P.kuhnTuckerObjective lambda x : ℝ) : EReal)) '' P.constraintSet) =
        (v : EReal) := by
    apply le_antisymm
    · calc
        sInf ((fun x => ((P.kuhnTuckerObjective lambda x : ℝ) : EReal)) '' P.constraintSet) ≤
            P.optimalValue := hsinf_upper
        _ = (v : EReal) := hoptimal
    · exact hsinf_lower
  exact ⟨hlambda_nonneg, v, hsinf_eq_v, hoptimal⟩

/-- An ordinary convex program with optimal value above negative infinity admits a
Kuhn–Tucker vector if a relative interior feasible point satisfies every nonaffine
inequality strictly. -/
theorem exists_kuhnTucker_of_strict_nonaffine
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r)
    (hoptimal_ne_bot : P.optimalValue ≠ (⊥ : EReal))
    (hstrict_feasible : P.HasStrictFeasiblePointOnNonaffineInequalityIndices) :
    ∃ lambda : Fin m → ℝ, P.IsKuhnTuckerVector lambda := by
  obtain ⟨v, lambda, hoptimal, hnonneg, hlower⟩ :=
    exists_multiplierLowerBound_of_strict_nonaffine P hoptimal_ne_bot hstrict_feasible
  exact ⟨lambda, isKuhnTuckerVector_of_lowerBound P lambda v hnonneg hlower hoptimal⟩

/-- At zero, the coordinate supporting slopes of the perturbation function are nonempty
under strict feasibility on the nonaffine inequalities and a nonbottom optimal value. -/
theorem perturbationSlopes_nonempty_of_strict_nonaffine
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r)
    (hoptimal_ne_bot : P.optimalValue ≠ (⊥ : EReal))
    (hstrict_feasible : P.HasStrictFeasiblePointOnNonaffineInequalityIndices) :
    Set.Nonempty ((dotProductEquiv ℝ (Fin m)) ⁻¹' subgradientInequalitySet P.perturbationFunction 0) := by
  obtain ⟨lambda, hKT⟩ :=
    exists_kuhnTucker_of_strict_nonaffine P hoptimal_ne_bot hstrict_feasible
  have hp0 := exists_real_perturbationFunction_zero P hoptimal_ne_bot hstrict_feasible
  refine ⟨-lambda, (ERealFunction.neg_mem_supportingSlopesAtZero_iff _ lambda).2 ?_⟩
  exact (isKuhnTuckerVector_iff_perturbation_support P lambda hp0).1 hKT

private lemma strictNonaffine_of_strictInequalities
    {n m : ℕ} (P : BookOrdinaryConvexProgram n m m)
    (hstrict_feasible :
      ∃ x : Fin n → ℝ,
        x ∈ euclideanRelativeInterior_fin n P.constraintSet ∧
          ∀ i : Fin m, P.inequalityConstraint i x < 0) :
    P.HasStrictFeasiblePointOnNonaffineInequalityIndices := by
  -- Start from the given strict-feasible witness on *all* inequality constraints.
  rcases hstrict_feasible with ⟨x, hxri, hxlt⟩
  have hxC : x ∈ P.constraintSet :=
    intrinsicInterior_subset (euclideanRelativeInterior_fin_eq_intrinsicInterior n _ ▸ hxri)
  -- Convert strict inequalities into the weak inequalities required for feasibility.
  have hineq : ∀ i : Fin m, P.inequalityConstraint i x ≤ 0 := by
    intro i
    exact le_of_lt (hxlt i)
  -- There are no equality constraints when `r = m`, so that feasibility block is vacuous.
  have heq : ∀ i : Fin (m - m), P.equalityConstraint i x = 0 := by
    intro i
    have hm : m - m = 0 := Nat.sub_self m
    exact (Fin.elim0 (Fin.cast hm i) : P.equalityConstraint i x = 0)
  -- Package the three blocks into membership in `P.feasibleSet`.
  have hxFeasible : x ∈ P.feasibleSet := by
    -- Unfold `feasibleSet` and close the conjunctive goal using `hxC`, `hineq`, and `heq`.
    simp [BookOrdinaryConvexProgram.feasibleSet, hxC, hineq, heq]
  -- The nonaffine strictness is immediate since we are strict on every inequality index.
  have hstrictNonaffine :
      ∀ i ∈ P.nonaffineInequalityIndices, P.inequalityConstraint i x < 0 := by
    intro i _
    exact hxlt i
  -- This is exactly the strict-feasible hypothesis used in Theorem 6.28.3.
  exact ⟨x, hxri, hxFeasible, hstrictNonaffine⟩

/-- Let `(P)` be an ordinary convex program with only inequality constraints,
so `P : BookOrdinaryConvexProgram n m m`. Assume that the optimal value of `(P)` is not `-∞`, and
that there exists `x ∈ ri C` such that `fᵢ(x) < 0` for every `i = 1, …, m`.
Then `(P)` admits a Kuhn--Tucker vector. -/
theorem exists_kuhnTucker_of_strict_inequalities
    {n m : ℕ} (P : BookOrdinaryConvexProgram n m m)
    (hoptimal_ne_bot : P.optimalValue ≠ (⊥ : EReal))
    (hstrict_feasible :
      ∃ x : Fin n → ℝ,
        x ∈ euclideanRelativeInterior_fin n P.constraintSet ∧
          ∀ i : Fin m, P.inequalityConstraint i x < 0) :
    ∃ lambda : Fin m → ℝ, P.IsKuhnTuckerVector lambda := by
  -- Convert the corollary's strict-feasibility hypothesis into the form required by Theorem 6.28.3.
  have hstrictNonaffine : P.HasStrictFeasiblePointOnNonaffineInequalityIndices :=
    strictNonaffine_of_strictInequalities
      P hstrict_feasible
  -- Apply Theorem 6.28.3 (proved just above) to obtain a Kuhn--Tucker vector.
  exact
    exists_kuhnTucker_of_strict_nonaffine
      P hoptimal_ne_bot hstrictNonaffine

/-- an affine-on-`Set.univ` function is affine on
`P.constraintSet`, by restricting the `Set.EqOn` witness. -/
private lemma affineOn_constraintSet_of_affineOn_univ
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) {f : (Fin n → ℝ) → ℝ}
    (hAffine : AffineOnSet (Fin n → ℝ) (Set.univ : Set (Fin n → ℝ)) f) :
    AffineOnSet (Fin n → ℝ) P.constraintSet f := by
  -- Unpack the global affine representative and reuse it on the smaller domain.
  rcases hAffine with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  intro x hx
  -- Membership in `Set.univ` is automatic, so the original `EqOn` applies.
  exact ha (Set.mem_univ x)

/-- if every inequality constraint is affine on `ℝ^n`, then no
inequality index lies in `P.nonaffineInequalityIndices`. -/
private lemma not_mem_nonaffine_of_affineConstraints
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r)
    (haffine_constraints : P.HasAffineConstraintFunctions) (i : Fin r) :
    i ∉ P.nonaffineInequalityIndices := by
  -- Unfold membership: being in `nonaffineInequalityIndices` means "not affine on `C`".
  intro hi
  -- But affineness on `ℝ^n` restricts to affineness on `C = P.constraintSet`.
  have hAffineC :
      AffineOnSet (Fin n → ℝ) P.constraintSet (P.inequalityConstraint i) :=
    affineOn_constraintSet_of_affineOn_univ P
      (haffine_constraints.1 i)
  -- Contradiction.
  exact hi hAffineC

/-- any feasible point is automatically strict on the (empty)
nonaffine inequality index set when all inequality constraints are affine. -/
private lemma strictNonaffine_of_affineConstraints
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r)
    (haffine_constraints : P.HasAffineConstraintFunctions) {x : Fin n → ℝ}
    (hxri : x ∈ euclideanRelativeInterior_fin n P.constraintSet)
    (hxFeasible : x ∈ P.feasibleSet) :
    P.HasStrictFeasiblePointOnNonaffineInequalityIndices := by
  -- Reuse the given feasible point and prove strictness by vacuity of the nonaffine index set.
  refine ⟨x, hxri, hxFeasible, ?_⟩
  intro i hi
  have hnot :
      i ∉ P.nonaffineInequalityIndices :=
    not_mem_nonaffine_of_affineConstraints
      P haffine_constraints i
  -- From `i ∈` and `i ∉` we get `False`, so the strict inequality holds trivially.
  exact False.elim (hnot hi)

/-- Let `(P)` be an ordinary convex program whose constraints are all of the
form `fᵢ(x) = ⟪aᵢ, x⟫ - αᵢ`, encoded here by requiring every inequality and equality constraint
function to be affine on `ℝ^n`. If the optimal value of `(P)` is not `-∞` and `(P)` has a
feasible solution in `ri C`, represented here by `intrinsicInterior ℝ P.constraintSet`, then
`(P)` admits a Kuhn--Tucker vector. -/
theorem exists_kuhnTucker_of_affine_constraints
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r)
    (haffine_constraints : P.HasAffineConstraintFunctions)
    (hoptimal_ne_bot : P.optimalValue ≠ (⊥ : EReal))
    (hfeasible_ri :
      ∃ x : Fin n → ℝ, x ∈ P.feasibleSet ∧ x ∈ intrinsicInterior ℝ P.constraintSet) :
    ∃ lambda : Fin m → ℝ, P.IsKuhnTuckerVector lambda := by
  -- Extract a feasible point; the intrinsic-interior information is not needed to make the
  -- strictness hypothesis of Theorem 6.28.3 vacuous under affine constraints.
  rcases hfeasible_ri with ⟨x, hxFeasible, hxII⟩
  have hxri : x ∈ euclideanRelativeInterior_fin n P.constraintSet := by
    rw [euclideanRelativeInterior_fin_eq_intrinsicInterior]
    exact hxII
  -- Under affine constraints, there are no nonaffine inequality indices, hence any feasible
  -- point is strict on that (empty) index set.
  have hstrict :
      P.HasStrictFeasiblePointOnNonaffineInequalityIndices :=
    strictNonaffine_of_affineConstraints
      P haffine_constraints hxri hxFeasible
  -- Apply Theorem 6.28.3 to obtain a Kuhn--Tucker vector.
  exact
    exists_kuhnTucker_of_strict_nonaffine
      P hoptimal_ne_bot hstrict

/-- For a program with a strict feasible point on the nonaffine inequality indices
and optimal value above `⊥`, a primal point is optimal exactly when it admits a
saddle multiplier, or equivalently a multiplier satisfying the explicit point conditions. -/
theorem optimal_iff_exists_saddle_and_pointConditions
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r)
    (hoptimal_ne_bot : P.optimalValue ≠ (⊥ : EReal))
    (hstrict_feasible : P.HasStrictFeasiblePointOnNonaffineInequalityIndices)
    (xBar : Fin n → ℝ) :
    (P.IsOptimalSolution xBar ↔ ∃ uStar : Fin m → ℝ, P.IsLagrangianSaddlePoint uStar xBar) ∧
      (P.IsOptimalSolution xBar ↔
        ∃ uStar : Fin m → ℝ, P.SatisfiesKuhnTuckerPointConditions uStar xBar) := by
  -- Extract the nonemptiness hypothesis required for the saddle characterization from strict feasibility.
  have hconstraint_nonempty : P.constraintSet.Nonempty :=
    constraintSet_nonempty_of_strict_nonaffine
      P hstrict_feasible
  -- The goal is a conjunction of two characterizations; prove them separately.
  refine And.intro ?_ ?_
  · -- First: optimality is equivalent to existence of a Lagrangian saddle point.
    constructor
    · intro hxOpt
      -- Strict feasibility and the value bound provide a Kuhn--Tucker multiplier vector `uStar` under the hypotheses.
      rcases
          exists_kuhnTucker_of_strict_nonaffine
            P hoptimal_ne_bot hstrict_feasible with
        ⟨uStar, huKT⟩
      -- The saddle characterization converts `(huKT, hxOpt)` into a Lagrangian saddle point.
      have hEquivs :=
        saddle_characterization
          P hconstraint_nonempty uStar xBar
      have hsaddle : P.IsLagrangianSaddlePoint uStar xBar :=
        (hEquivs.1).mp ⟨huKT, hxOpt⟩
      -- Package the saddle point as the required existential witness.
      refine ⟨uStar, hsaddle⟩
    · rintro ⟨uStar, hsaddle⟩
      -- Project primal optimality from the saddle characterization.
      have hEquivs :=
        saddle_characterization
          P hconstraint_nonempty uStar xBar
      have hKT_opt : P.IsKuhnTuckerVector uStar ∧ P.IsOptimalSolution xBar :=
        (hEquivs.1).mpr hsaddle
      exact hKT_opt.2
  · -- Second: optimality is equivalent to existence of explicit Kuhn--Tucker point conditions.
    constructor
    · intro hxOpt
      -- Use strict feasibility and the value bound to obtain a Kuhn–Tucker vector.
      rcases
          exists_kuhnTucker_of_strict_nonaffine
            P hoptimal_ne_bot hstrict_feasible with
        ⟨uStar, huKT⟩
      -- Convert to a saddle point and then to the explicit point conditions.
      have hEquivs :=
        saddle_characterization
          P hconstraint_nonempty uStar xBar
      have hsaddle : P.IsLagrangianSaddlePoint uStar xBar :=
        (hEquivs.1).mp ⟨huKT, hxOpt⟩
      have hconds : P.SatisfiesKuhnTuckerPointConditions uStar xBar :=
        (hEquivs.2).mp hsaddle
      -- Package the conditions as the required existential witness.
      refine ⟨uStar, hconds⟩
    · rintro ⟨uStar, hconds⟩
      -- Convert explicit conditions back to a saddle point, then project optimality.
      have hEquivs :=
        saddle_characterization
          P hconstraint_nonempty uStar xBar
      have hsaddle : P.IsLagrangianSaddlePoint uStar xBar :=
        (hEquivs.2).mpr hconds
      have hKT_opt : P.IsKuhnTuckerVector uStar ∧ P.IsOptimalSolution xBar :=
        (hEquivs.1).mpr hsaddle
      exact hKT_opt.2

end BookOrdinaryConvexProgram
