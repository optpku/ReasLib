/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.NonnegativeOrthant.FirstOrder
public import ReasLib.Optimization.Optimality.KKT.Basic
import ReasLib.Analysis.Calculus.Gradient.Euclidean
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Critical points on the nonnegative orthant

At a critical point, both the point and the gradient are coordinatewise
nonnegative, and the product of each coordinate with the corresponding
gradient coordinate vanishes. These conditions are equivalent to a
first-order variational inequality over the orthant and to the existence of
a Karush–Kuhn–Tucker multiplier. A differentiable local minimum on the
orthant satisfies them.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 9.
-/

public section

noncomputable section

open scoped BigOperators

namespace NonnegativeOrthant

variable {n : ℕ}

/-- A critical point for the nonnegative-orthant problem satisfies feasibility,
gradient nonnegativity, and vanishing products of corresponding point and gradient coordinates. -/
structure IsCriticalPoint
    (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n)) : Prop where
  feasible : ∀ i : Fin n, 0 ≤ f i
  gradientNonneg : ∀ i : Fin n, 0 ≤ gradient J f i
  complementarity : ∀ i : Fin n, f i * gradient J f i = 0

/-- Build a critical-point certificate from the three defining coordinatewise
conditions. -/
@[expose, reducible] def ofConditions
    {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n)}
    (hFeasible : ∀ i : Fin n, 0 ≤ f i)
    (hGradientNonneg : ∀ i : Fin n, 0 ≤ gradient J f i)
    (hComplementarity : ∀ i : Fin n, f i * gradient J f i = 0) :
    IsCriticalPoint J f where
  feasible := hFeasible
  gradientNonneg := hGradientNonneg
  complementarity := hComplementarity

/-- A critical point lies in the nonnegative orthant. -/
theorem IsCriticalPoint.mem_feasibleSet
    {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n)}
    (h : IsCriticalPoint J f) :
    f ∈ dual_problem_feasible_set n := by
  rw [mem_dual_problem_feasible_set]
  exact h.feasible

/-- If a coordinate of the gradient is strictly positive at a critical point,
then the corresponding coordinate of `f` vanishes. -/
theorem IsCriticalPoint.eq_zero_of_gradient_pos
    {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n)}
    (h : IsCriticalPoint J f)
    {i : Fin n}
    (hgrad : 0 < gradient J f i) :
    f i = 0 := by
  refine (mul_eq_zero.mp (h.complementarity i)).resolve_right (ne_of_gt hgrad)

/-- The gradient of the coordinate constraint `fun x ↦ x i` is the `i`-th
standard basis vector. -/
private theorem coordinateConstraintGradient
    (i : Fin n)
    (f : EuclideanSpace ℝ (Fin n)) :
    gradient (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) f =
      EuclideanSpace.single i (1 : ℝ) := by
  ext j
  change gradient (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) f j =
    (EuclideanSpace.single i (1 : ℝ)) j
  -- Evaluate the derivative of the coordinate projection on the `j`-th basis vector.
  rw [gradient_apply_eq_fderiv_single, (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 f i).fderiv]
  change (EuclideanSpace.single j (1 : ℝ)) i = (EuclideanSpace.single i (1 : ℝ)) j
  by_cases hij : i = j
  · subst j
    rfl
  · simp only [PiLp.single_apply, ite_eq_right hij, ite_eq_right (Ne.symm hij)]

/-- The KKT stationarity sum for the coordinate constraints, with the gradient
coordinates as multipliers, reproduces the objective gradient. -/
private theorem orthantStationarity
    (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n)) :
    gradient J f =
      ∑ i : Fin n, gradient J f i • gradient (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) f := by
  -- Expand `gradient J f` in the Euclidean basis and then replace basis vectors by the
  -- gradients of the coordinate constraints.
  calc
    gradient J f = ∑ i : Fin n, gradient J f i • EuclideanSpace.basisFun (Fin n) ℝ i := by
      simpa [EuclideanSpace.basisFun_repr] using
        ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (gradient J f)).symm
    _ = ∑ i : Fin n, gradient J f i • EuclideanSpace.single i (1 : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [EuclideanSpace.basisFun_apply]
    _ = ∑ i : Fin n, gradient J f i • gradient (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) f := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [coordinateConstraintGradient (i := i) (f := f)]

/-- The orthant critical-point conditions are exactly the KKT conditions for the
constraint family `fun i x ↦ x i` with multiplier `fun i ↦ gradient J f i`. -/
theorem isCriticalPoint_iff_isMultiplier
    (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n)) :
    IsCriticalPoint J f ↔
      KKT.IsMultiplier J (fun i x ↦ x i) f (fun i ↦ gradient J f i) := by
  constructor
  · intro h
    -- Repackage the orthant critical-point data as the four KKT clauses.
    refine KKT.ofConditions (orthantStationarity J f) ?_ ?_ ?_
    · exact h.gradientNonneg
    · exact h.feasible
    · intro i
      simpa [mul_comm] using h.complementarity i
  · intro h
    -- Read the KKT data back as feasibility, gradient nonnegativity, and complementarity.
    refine ofConditions h.primalFeasible h.dualNonneg ?_
    intro i
    simpa [mul_comm] using h.complementarity i

/-- At an orthant critical point, the objective gradient coordinates are KKT
multipliers for the coordinate constraints. -/
theorem IsCriticalPoint.isMultiplier
    {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n)}
    (h : IsCriticalPoint J f) :
    KKT.IsMultiplier J (fun i x ↦ x i) f (fun i ↦ gradient J f i) :=
  (isCriticalPoint_iff_isMultiplier J f).mp h

/-- `IsCriticalPoint J f` is equivalent to feasibility on the nonnegative
orthant together with gradient nonnegativity and complementarity. -/
theorem isCriticalPoint_iff
    (J : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n)) :
    IsCriticalPoint J f ↔
      f ∈ dual_problem_feasible_set n ∧
        (∀ i : Fin n, 0 ≤ gradient J f i) ∧
          (∀ i : Fin n, f i * gradient J f i = 0) := by
  constructor
  · intro h
    -- Expand the structure fields into the coordinate conditions.
    exact ⟨h.mem_feasibleSet, h.gradientNonneg, h.complementarity⟩
  · rintro ⟨hf, hgrad, hcomp⟩
    -- Turn feasible-set membership back into the coordinatewise feasibility field.
    refine ofConditions ?_ hgrad hcomp
    simpa [mem_dual_problem_feasible_set] using hf

/-- A feasible local minimizer of a continuously differentiable objective on the
nonnegative orthant is an orthant critical point. -/
theorem isCriticalPoint_of_isLocalMinOn
    {J : EuclideanSpace ℝ (Fin n) → ℝ}
    {fStar : EuclideanSpace ℝ (Fin n)}
    (hJ : ContDiff ℝ 1 J)
    (hfStar : fStar ∈ dual_problem_feasible_set n)
    (hmin : IsLocalMinOn J (dual_problem_feasible_set n) fStar) :
    IsCriticalPoint J fStar :=
  ofConditions
    (coordinate_nonneg hfStar)
    (gradient_nonneg hJ hfStar hmin)
    (complementarity hJ hfStar hmin)

end NonnegativeOrthant
