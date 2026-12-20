/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.ClarkeDifferential.ConvexComposite
public import ReasLib.Optimization.Problems.ConvexComposite
import ReasLib.Optimization.Optimality.NonsmoothStationarity
import ReasLib.Analysis.Calculus.ClarkeDirectionalDerivative
import ReasLib.Analysis.Convex.Lipschitz

/-!
# First-order models for convex composite objectives

For a smooth inner map followed by a convex outer function, the directional
model is the supremum of the outer subgradient pairings with the linearized
step. It is continuous in the direction and equals the composite objective's
Clarke directional derivative. With local Lipschitz continuity, nonnegativity
in every direction is equivalent to zero belonging to the Clarke differential.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 14.
-/

public section

namespace ReasLib.ConvexComposite

variable {n m : ℕ}

/-- The first-order model of the composite objective at `x` along `d` is the supremum
of the directional values from subgradients of its convex outer function. -/
@[expose] noncomputable def firstOrderModel
    (problem : ConvexComposite (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))
    (x d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  compositeNonsmoothDF problem.outerFunction problem.smoothMap x d

/-- The first-order model is the unbundled directional supremum for the stored
convex outer function and smooth inner map. -/
@[simp] theorem firstOrderModel_eq_compositeNonsmoothDF
    (problem : ConvexComposite (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))
    (x d : EuclideanSpace ℝ (Fin n)) :
    problem.firstOrderModel x d =
      compositeNonsmoothDF problem.outerFunction problem.smoothMap x d :=
  rfl

/-- The Clarke directional derivative of the composite objective equals the first-order
model in the same direction. -/
theorem clarkeDirectionalDeriv_eq_firstOrderModel
    (problem : ConvexComposite (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))
    (x d : EuclideanSpace ℝ (Fin n)) :
    clarkeDirectionalDeriv problem.objective x d = problem.firstOrderModel x d := by
  exact clarkeDirectionalDeriv_comp_eq_compositeNonsmoothDF
    problem.outerFunction problem.smoothMap x d
    problem.smoothMap_contDiff problem.outerFunction_convex

/-- Every Clarke directional derivative of the composite objective at `x` is
nonnegative exactly when the first-order model at `x` is nonnegative in every direction. -/
theorem stationaryCondition_iff_nonneg_firstOrderModel
    (problem : ConvexComposite (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin n)) :
    (∀ d : EuclideanSpace ℝ (Fin n), 0 ≤ clarkeDirectionalDeriv problem.objective x d) ↔
      ∀ d : EuclideanSpace ℝ (Fin n), 0 ≤ problem.firstOrderModel x d := by
  exact compositeNonsmoothStationaryCondition_iff_nonneg_compositeNonsmoothDF
    problem.outerFunction problem.smoothMap x
    problem.smoothMap_contDiff problem.outerFunction_convex

/-- For a composite objective locally Lipschitz at `x`, zero belongs to its Clarke
differential at `x` exactly when the first-order model is nonnegative in every direction. -/
theorem zero_mem_clarkeDifferential_iff_nonneg_firstOrderModel
    (problem : ConvexComposite (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin n))
    [LocallyLipschitzAt problem.objective x] :
    0 ∈ clarkeDifferential problem.objective x ↔
      ∀ d : EuclideanSpace ℝ (Fin n), 0 ≤ problem.firstOrderModel x d := by
  rw [← isClarkeStationaryPoint_iff_zero_mem_clarkeDifferential, isClarkeStationaryPoint_iff]
  exact problem.stationaryCondition_iff_nonneg_firstOrderModel x

/-- At a fixed point `x`, the first-order model of a convex composite problem is
continuous in the direction. -/
theorem continuous_firstOrderModel
    (problem : ConvexComposite (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin n)) : Continuous (problem.firstOrderModel x) := by
  have hlocal : LocallyLipschitzAt problem.outerFunction (problem.smoothMap x) :=
    convexOn_univ_locallyLipschitzAt
      problem.outerFunction (problem.smoothMap x) problem.outerFunction_convex
  obtain ⟨ε, hε, K, hK⟩ := locallyLipschitzAt_iff.mp hlocal
  have hClarke :=
    (clarkeDirectionalDerivReal_lipschitzWith_of_closedBall hlocal ⟨ε, hε, hK⟩).continuous
  have heq : problem.firstOrderModel x =
      (fun v ↦ clarkeDirectionalDerivReal problem.outerFunction (problem.smoothMap x) v) ∘
        (fderiv ℝ problem.smoothMap x : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) := by
    funext d
    rw [firstOrderModel_eq_compositeNonsmoothDF]
    exact compositeNonsmoothDF_eq_clarkeDirectionalDerivReal
      problem.outerFunction problem.smoothMap x d problem.outerFunction_convex
  rw [heq]
  exact hClarke.comp (fderiv ℝ problem.smoothMap x).continuous

end ReasLib.ConvexComposite

@[inherit_doc ReasLib.ConvexComposite.firstOrderModel]
scoped[CompositeNonsmooth] notation:100 "DF[" problem "](" x ", " d ")" =>
  ReasLib.ConvexComposite.firstOrderModel problem x d
