/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.ConvexProgram.KuhnTucker
import Mathlib.Tactic.Ring

/-!
# Minimizers of the Kuhn–Tucker objective

For fixed multipliers, `BookOrdinaryConvexProgram.IsKuhnTuckerObjectiveMinimizer`
expresses attainment of the weighted objective's infimum over the program's ambient
constraint set. The predicate is equivalent to membership in that set together with
`IsMinOn` for the weighted objective.

Nonnegative inequality multipliers preserve convexity of their weighted constraint
terms, and the weighted equality terms are affine. If the original objective is
strictly convex on the ambient set, the weighted objective remains strictly convex
there and its minimizer is unique whenever the infimum is attained.
-/

public section

open scoped BigOperators Pointwise

namespace BookOrdinaryConvexProgram

/-- A point attains the infimum of the Kuhn--Tucker objective over the ambient constraint set
`C = P.constraintSet`. -/
@[expose] def IsKuhnTuckerObjectiveMinimizer
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ) (x : Fin n → ℝ) : Prop :=
  x ∈ P.constraintSet ∧
    ∀ z ∈ P.constraintSet, P.kuhnTuckerObjective lambda x ≤ P.kuhnTuckerObjective lambda z

/-- The weighted sum of the equality-constraint terms is convex on
the ambient constraint set because each equality constraint is affine there. -/
private lemma convexOn_weightedEqualitySum
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ) :
    ConvexOn ℝ P.constraintSet
      (fun x ↦ ∑ i : Fin (m - r), P.equalityMultipliers lambda i * P.equalityConstraint i x) := by
  -- Each weighted equality constraint is convex because affine functions stay affine after
  -- scalar multiplication.
  have hequality_term :
      ∀ i : Fin (m - r),
        ConvexOn ℝ P.constraintSet
          (fun x ↦ P.equalityMultipliers lambda i * P.equalityConstraint i x) := by
    intro i
    rcases P.equalityConstraint_affineOn i with ⟨a, ha⟩
    have hscaled_affine_raw :
        ConvexOn ℝ P.constraintSet ((P.equalityMultipliers lambda i) • a) := by
      refine ⟨P.convex_constraintSet, ?_⟩
      intro x hx y hy α β hα hβ hαβ
      exact
        le_of_eq
          (Convex.combo_affine_apply
            (x := x) (y := y) (a := α) (b := β)
            (f := (P.equalityMultipliers lambda i) • a) hαβ)
    have hscaled_affine :
        ConvexOn ℝ P.constraintSet (fun x ↦ P.equalityMultipliers lambda i * a x) := by
      exact hscaled_affine_raw
    refine hscaled_affine.congr ?_
    intro x hx
    simp [ha hx]
  -- Summing finitely many convex equality terms preserves convexity.
  have hequality_sum :
      ConvexOn ℝ P.constraintSet
        (fun x ↦ ∑ i : Fin (m - r), P.equalityMultipliers lambda i * P.equalityConstraint i x) := by
    classical
    have hs :
        ∀ s : Finset (Fin (m - r)),
          ConvexOn ℝ P.constraintSet
            (fun x ↦ Finset.sum s (fun i ↦ P.equalityMultipliers lambda i * P.equalityConstraint i x)) := by
      intro s
      induction s using Finset.induction with
      | empty =>
          simpa using (convexOn_const (s := P.constraintSet) (c := (0 : ℝ)) P.convex_constraintSet)
      | @insert i s hi hs =>
          simp only [Finset.sum_insert hi]
          exact (hequality_term i).add hs
    simpa using hs Finset.univ
  exact hequality_sum

/-- The weighted constraint-correction term in the Kuhn--Tucker
objective is convex on the ambient constraint set when the inequality multipliers are
nonnegative. -/
private lemma convexOn_constraintCorrection
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ)
    (hlambda_nonneg : ∀ i : Fin r, 0 ≤ P.inequalityMultipliers lambda i) :
    ConvexOn ℝ P.constraintSet
      (fun x ↦
        (∑ i : Fin r, P.inequalityMultipliers lambda i * P.inequalityConstraint i x) +
          ∑ i : Fin (m - r), P.equalityMultipliers lambda i * P.equalityConstraint i x) := by
  -- The inequality terms are convex because convexity is preserved by nonnegative scaling.
  have hineq_term :
      ∀ i : Fin r,
        ConvexOn ℝ P.constraintSet
          (fun x ↦ P.inequalityMultipliers lambda i * P.inequalityConstraint i x) := by
    intro i
    simpa [smul_eq_mul] using
      (ConvexOn.smul (c := P.inequalityMultipliers lambda i)
        (hc := hlambda_nonneg i) (P.inequalityConstraint_convexOn i))
  have hineq_sum :
      ConvexOn ℝ P.constraintSet
        (fun x ↦ ∑ i : Fin r, P.inequalityMultipliers lambda i * P.inequalityConstraint i x) := by
    classical
    have hs :
        ∀ s : Finset (Fin r),
          ConvexOn ℝ P.constraintSet
            (fun x ↦ Finset.sum s (fun i ↦ P.inequalityMultipliers lambda i * P.inequalityConstraint i x)) := by
      intro s
      induction s using Finset.induction with
      | empty =>
          simpa using (convexOn_const (s := P.constraintSet) (c := (0 : ℝ)) P.convex_constraintSet)
      | @insert i s hi hs =>
          simp only [Finset.sum_insert hi]
          exact (hineq_term i).add hs
    simpa using hs Finset.univ
  -- The equality contribution is convex by the affine-on argument above.
  have hequality_sum :
      ConvexOn ℝ P.constraintSet
        (fun x ↦ ∑ i : Fin (m - r), P.equalityMultipliers lambda i * P.equalityConstraint i x) :=
    convexOn_weightedEqualitySum P lambda
  -- Adding the two convex pieces yields the full constraint correction.
  exact ConvexOn.add hineq_sum hequality_sum

/-- A restricted Kuhn–Tucker objective minimizer is an ambient-set member satisfying
the minimum comparison on that set. -/
theorem isKuhnTuckerObjectiveMinimizer_iff
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ) (x : Fin n → ℝ) :
    P.IsKuhnTuckerObjectiveMinimizer lambda x ↔
      x ∈ P.constraintSet ∧ IsMinOn (P.kuhnTuckerObjective lambda) P.constraintSet x := by
  rw [IsKuhnTuckerObjectiveMinimizer, isMinOn_iff]

/-- Let `(P)` be an ordinary convex program and let `lambda` have nonnegative
inequality coefficients. If `f₀` is strictly convex on `C`, then the function
`h = f₀ + λ₁ f₁ + ⋯ + λ_m f_m = P.kuhnTuckerObjective lambda` is strictly convex on `C`, so the
infimum of `h` is attained at a unique point if attained at all. -/
theorem strictConvexOn_kuhnTuckerObjective_and_unique
    {n m r : ℕ} (P : BookOrdinaryConvexProgram n m r) (lambda : Fin m → ℝ)
    (hlambda_nonneg : ∀ i : Fin r, 0 ≤ P.inequalityMultipliers lambda i)
    (hstrict : StrictConvexOn ℝ P.constraintSet P.objective) :
    StrictConvexOn ℝ P.constraintSet (P.kuhnTuckerObjective lambda) ∧
      ((∃ x, P.IsKuhnTuckerObjectiveMinimizer lambda x) →
        ∃! x, P.IsKuhnTuckerObjectiveMinimizer lambda x) := by
  -- First package the weighted constraint terms into a single convex correction on `C`.
  have hconstraint_correction :
      ConvexOn ℝ P.constraintSet
        (fun x ↦
          (∑ i : Fin r, P.inequalityMultipliers lambda i * P.inequalityConstraint i x) +
            ∑ i : Fin (m - r), P.equalityMultipliers lambda i * P.equalityConstraint i x) :=
    convexOn_constraintCorrection P lambda hlambda_nonneg
  -- Adding a convex correction to the strictly convex objective keeps strict convexity.
  have hstrict_with_correction :
      StrictConvexOn ℝ P.constraintSet
        (fun x ↦
          P.objective x +
            ((∑ i : Fin r, P.inequalityMultipliers lambda i * P.inequalityConstraint i x) +
              ∑ i : Fin (m - r), P.equalityMultipliers lambda i * P.equalityConstraint i x)) := by
    exact hstrict.add_convexOn hconstraint_correction
  -- This left-associated sum is exactly the Kuhn--Tucker objective.
  have hstrict_kuhn :
      StrictConvexOn ℝ P.constraintSet (P.kuhnTuckerObjective lambda) := by
    refine hstrict_with_correction.congr ?_
    intro x hx
    unfold BookOrdinaryConvexProgram.kuhnTuckerObjective
    ring_nf
  constructor
  · exact hstrict_kuhn
  · intro hex
    rcases hex with ⟨x, hx⟩
    refine ⟨x, hx, ?_⟩
    intro y hy
    -- Repackage both minimizer witnesses as `IsMinOn` hypotheses on `P.constraintSet`.
    have hx_min :
        IsMinOn (P.kuhnTuckerObjective lambda) P.constraintSet x :=
      ((P.isKuhnTuckerObjectiveMinimizer_iff lambda x).1 hx).2
    have hy_min :
        IsMinOn (P.kuhnTuckerObjective lambda) P.constraintSet y :=
      ((P.isKuhnTuckerObjectiveMinimizer_iff lambda y).1 hy).2
    -- Strict convexity on `C` gives uniqueness of a global minimizer once attainment is known.
    exact (hstrict_kuhn.eq_of_isMinOn hx_min hy_min hx.1 hy.1).symm

end BookOrdinaryConvexProgram
