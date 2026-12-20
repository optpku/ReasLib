/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import ReasLib.Analysis.Normed.Operator.Bilinear
import Mathlib.Algebra.Order.Archimedean.Defs

/-!
# Primal-dual smoothing parameters

The two smoothing parameters scale the weighted coupling norm by the square
roots of the reciprocal prox-budget ratios. For the case with zero smooth
part, the module records formulas for the smoothing parameter and smoothness
constant at a prescribed accuracy and bounds the resulting real iteration
threshold by a natural index plus one.
-/

namespace ReasLib.Optimization.Duality

/-- The ordered pair of primal-dual smoothing parameters for budgets `D1` and `D2`,
scalar operator norm `opNorm12`, and weights `lambda1` and `lambda2`. The two
weighted norm factors are scaled by the square roots of the reciprocal budget
ratios `D2 / D1` and `D1 / D2`, respectively. -/
@[expose] public noncomputable def smoothingParameters
    (D1 D2 opNorm12 lambda1 lambda2 : ℝ) : ℝ × ℝ :=
  ( lambda1 * opNorm12 * Real.sqrt (D2 / D1)
  , lambda2 * opNorm12 * Real.sqrt (D1 / D2) )

/-- The first smoothing parameter is the first weight times the scalar operator
norm, scaled by the square root of the second budget divided by the first. -/
public theorem smoothingParameters_fst
    (D1 D2 opNorm12 lambda1 lambda2 : ℝ) :
    (smoothingParameters D1 D2 opNorm12 lambda1 lambda2).1 =
      lambda1 * opNorm12 * Real.sqrt (D2 / D1) := by
  rfl

/-- The second smoothing parameter is the second weight times the scalar operator
norm, scaled by the square root of the first budget divided by the second. -/
public theorem smoothingParameters_snd
    (D1 D2 opNorm12 lambda1 lambda2 : ℝ) :
    (smoothingParameters D1 D2 opNorm12 lambda1 lambda2).2 =
      lambda2 * opNorm12 * Real.sqrt (D1 / D2) := by
  rfl

/-- For accuracy `ε > 0` and prox supremum `D2`, the zero-smooth-part parameter formulas
give `μ = ε / (2 * D2)` and `Lμ = (D2 / (2 * σ2)) * (‖A‖² / ε)`, where `‖A‖`
denotes the signed pairing supremum over the two unit spheres. The resulting real
iteration threshold is bounded by `N + 1` for some natural number `N`. -/
public theorem zeroSmoothPart_parameters {E1 E2 : Type*} [NormedAddCommGroup E1]
    [NormedSpace ℝ E1] [FiniteDimensional ℝ E1] [NormedAddCommGroup E2]
    [NormedSpace ℝ E2] [FiniteDimensional ℝ E2] (Q2 : Set E2)
    (A : E1 →L[ℝ] (E2 →L[ℝ] ℝ)) (d2 : E2 → ℝ) (σ1 σ2 D1 : ℝ) (ε : ℝ) (hε : 0 < ε) :
    let A' : E1 →ₗ[ℝ] Module.Dual ℝ E2 :=
      { toFun := fun x => (A x).toLinearMap
        map_add' := by
          intro x y
          ext u
          simp
        map_smul' := by
          intro c x
          ext u
          simp }
    let D2 : ℝ := sSup (d2 '' Q2)
    ∃ μ Lμ : ℝ, ∃ N : ℕ,
      μ = ε / (2 * D2) ∧
        Lμ = (D2 / (2 * σ2)) * (LinearMap.unitSpherePairingSup A' ^ 2 / ε) ∧
          (4 * LinearMap.unitSpherePairingSup A' / ε) *
              Real.sqrt (D1 * D2 / (σ1 * σ2)) ≤ (N : ℝ) + 1 := by
  have _ : ε ≠ 0 := ne_of_gt hε
  dsimp
  set A' : E1 →ₗ[ℝ] Module.Dual ℝ E2 :=
      { toFun := fun x => (A x).toLinearMap
        map_add' := by
          intro x y
          ext u
          simp
        map_smul' := by
          intro c x
          ext u
          simp }
  let D2 : ℝ := sSup (d2 '' Q2)
  let opNorm := A'.unitSpherePairingSup
  obtain ⟨N, hN⟩ := exists_nat_ge
    ((4 * opNorm / ε) * Real.sqrt (D1 * D2 / (σ1 * σ2)) - 1)
  exact ⟨ε / (2 * D2), (D2 / (2 * σ2)) * (opNorm ^ 2 / ε), N,
    rfl, rfl, sub_le_iff_le_add.mp hN⟩

end ReasLib.Optimization.Duality
