/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.QuadraticError
public import ReasLib.LinearAlgebra.Matrix.PosDef.Sqrt
public import ReasLib.Optimization.Algorithms.GradientDescent.QuadraticRate
public import ReasLib.Optimization.LineSearch.Step
import ReasLib.Analysis.Matrix.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Exact preconditioned steps for positive-definite quadratics

For a quadratic with Hessian `G`, a preconditioner `H` gives the search direction
`-H g`. When both matrices are positive definite, changing coordinates by
`H⁻¹ᐟ²` around the minimizer converts the exact line search into an ordinary
steepest-descent line search for a quadratic with Hessian `H¹ᐟ² G H¹ᐟ²`.

The extreme eigenvalues of `H G` give a Kantorovich contraction factor for both
the objective gap and the quadratic error energy.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 5.
-/

public section

open Matrix
open scoped MatrixOrder

namespace GradientDescent.PreconditionedQuadratic

noncomputable section

variable {n : ℕ}

/-- The explicit Newton-like trial point
`xk - α • Matrix.toEuclideanLin Hk gk` used in the exact line search. -/
abbrev step (Hk : Matrix (Fin n) (Fin n) ℝ) (xk gk : EuclideanSpace ℝ (Fin n)) (α : ℝ) : EuclideanSpace ℝ (Fin n) :=
  xk - α • Matrix.toEuclideanLin Hk gk

/-- The Newton-like search direction `-Matrix.toEuclideanLin Hk gk`. -/
abbrev direction (Hk : Matrix (Fin n) (Fin n) ℝ) (gk : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  -Matrix.toEuclideanLin Hk gk

/-- An exact preconditioned step minimizes the profile on the nonnegative ray from `xk`
along `direction Hk gk`. -/
abbrev IsExactStep
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (Hk : Matrix (Fin n) (Fin n) ℝ) (xk gk : EuclideanSpace ℝ (Fin n)) (α : ℝ) : Prop :=
  IsExactLineSearchStepOnNonnegativeRay f xk (direction Hk gk) α

/-- The preconditioned trial point is the point at parameter `α` on the ray from `xk`
along `direction Hk gk`. -/
@[simp] theorem step_eq_add_smul_direction
    (Hk : Matrix (Fin n) (Fin n) ℝ) (xk gk : EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    step Hk xk gk α =
      xk + α • direction Hk gk := by
  simp [step, direction, sub_eq_add_neg]

/-- The line-search profile of a quadratic along the preconditioned direction evaluates the
quadratic at the preconditioned trial point. -/
@[simp] theorem profile_apply
    (G Hk : Matrix (Fin n) (Fin n) ℝ) (b xk gk : EuclideanSpace ℝ (Fin n)) (c α : ℝ) :
    LineSearch.profile (quadraticObjective G b c) xk
        (direction Hk gk) α =
      quadraticObjective G b c (step Hk xk gk α) := by
  rw [LineSearch.profile_apply, step_eq_add_smul_direction]

/-- Along the Newton-like ray
`α ↦ xk - α • Matrix.toEuclideanLin Hk gk`, the quadratic suboptimality is a scalar
quadratic polynomial in `α`. -/
theorem gap_step
    {G Hk : Matrix (Fin n) (Fin n) ℝ} {b xStar xk gk : EuclideanSpace ℝ (Fin n)} {c α : ℝ}
    (hGpos : G.PosDef)
    (hGrad : HasGradientAt (quadraticObjective G b c) gk xk) :
    Matrix.QuadraticError.gap G b c xStar (step Hk xk gk α) =
      Matrix.QuadraticError.gap G b c xStar xk -
        α * dotProduct gk (Matrix.toEuclideanLin Hk gk) +
          (α ^ 2 / 2 : ℝ) *
            dotProduct (Matrix.toEuclideanLin Hk gk)
              (Matrix.toEuclideanLin G (Matrix.toEuclideanLin Hk gk)) := by
  let u : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin Hk gk
  have hGsymm : G.IsSymm := hGpos.isSymm
  have hExpand :=
    quadraticObjective_eq_at_reference_add_gradient_displacement G b c hGsymm xk (-α • u)
  have hRayExpand :
      quadraticObjective G b c (step Hk xk gk α) =
        quadraticObjective G b c xk +
          dotProduct gk (-α • u) +
          (1 / 2 : ℝ) * dotProduct (-α • u) (G.mulVec (-α • u)) := by
    -- Expand at `xk`; the Newton-like point is exactly the displacement `-α • u`.
    simpa [step, u, sub_eq_add_neg, add_assoc, hGrad.gradient] using hExpand
  have hLinear :
      dotProduct gk (-α • u) = -α * dotProduct gk u := by
    rw [dotProduct_smul]
    ring
  have hQuadratic :
      (1 / 2 : ℝ) * dotProduct (-α • u) (G.mulVec (-α • u)) =
        (α ^ 2 / 2 : ℝ) * dotProduct u (Matrix.toEuclideanLin G u) := by
    have hMulVecScale : G.mulVec (-α • u) = -α • G.mulVec u := by
      simpa using (Matrix.mulVec_smul G (-α) u.ofLp)
    -- The quadratic remainder scales by `(-α)^2 = α^2` along the ray.
    calc
      (1 / 2 : ℝ) * dotProduct (-α • u) (G.mulVec (-α • u))
          = (1 / 2 : ℝ) * dotProduct (-α • u) (-α • Matrix.toEuclideanLin G u) := by
              rw [hMulVecScale]
              rfl
      _ = (1 / 2 : ℝ) * (((-α) * (-α)) * dotProduct u (Matrix.toEuclideanLin G u)) := by
            simp [smul_dotProduct, dotProduct_smul, mul_assoc]
      _ = (α ^ 2 / 2 : ℝ) * dotProduct u (Matrix.toEuclideanLin G u) := by
            ring
  -- Subtract the minimizer value and normalize the scalar coefficients.
  calc
    Matrix.QuadraticError.gap G b c xStar (step Hk xk gk α)
        = quadraticObjective G b c xk + dotProduct gk (-α • u) +
            (1 / 2 : ℝ) * dotProduct (-α • u) (G.mulVec (-α • u)) -
            quadraticObjective G b c xStar := by
              simpa [Matrix.QuadraticError.gap, sub_eq_add_neg] using hRayExpand
    _ = Matrix.QuadraticError.gap G b c xStar xk + dotProduct gk (-α • u) +
          (1 / 2 : ℝ) * dotProduct (-α • u) (G.mulVec (-α • u)) := by
            unfold Matrix.QuadraticError.gap
            ring
    _ = Matrix.QuadraticError.gap G b c xStar xk + (-α) * dotProduct gk u +
          (1 / 2 : ℝ) * dotProduct (-α • u) (G.mulVec (-α • u)) := by
            rw [hLinear]
    _ = Matrix.QuadraticError.gap G b c xStar xk - α * dotProduct gk u +
          (1 / 2 : ℝ) * dotProduct (-α • u) (G.mulVec (-α • u)) := by
            ring
    _ = Matrix.QuadraticError.gap G b c xStar xk - α * dotProduct gk u +
          (α ^ 2 / 2 : ℝ) * dotProduct u (Matrix.toEuclideanLin G u) := by
            rw [hQuadratic]
    _ = Matrix.QuadraticError.gap G b c xStar xk -
          α * dotProduct gk (Matrix.toEuclideanLin Hk gk) +
          (α ^ 2 / 2 : ℝ) *
            dotProduct (Matrix.toEuclideanLin Hk gk)
              (Matrix.toEuclideanLin G (Matrix.toEuclideanLin Hk gk)) := by
            simp [u]

/-- Substituting the stationary trial step
`alphaTrial = a / cRay` into the quadratic Newton-like ray model yields the reduced scalar gap
`gap_k - a^2 / (2 * cRay)`. -/
theorem gap_trial
    {G Hk : Matrix (Fin n) (Fin n) ℝ} {b xStar xk gk : EuclideanSpace ℝ (Fin n)} {c a cRay : ℝ}
    (hGpos : G.PosDef)
    (hGrad : HasGradientAt (quadraticObjective G b c) gk xk)
    (ha : a = dotProduct gk (Matrix.toEuclideanLin Hk gk))
    (hcRay :
      cRay = dotProduct (Matrix.toEuclideanLin Hk gk)
        (Matrix.toEuclideanLin G (Matrix.toEuclideanLin Hk gk)))
    (hcRay_pos : 0 < cRay) :
    Matrix.QuadraticError.gap G b c xStar (step Hk xk gk (a / cRay)) =
      Matrix.QuadraticError.gap G b c xStar xk - a ^ (2 : ℕ) / (2 * cRay) := by
  -- Evaluate the quadratic ray at the stationary trial step `a / cRay`.
  rw [gap_step (G := G) (Hk := Hk) (b := b)
    (xStar := xStar) (xk := xk) (gk := gk) (c := c) (α := a / cRay) hGpos hGrad]
  rw [← ha, ← hcRay]
  have hcRay_ne : cRay ≠ 0 := ne_of_gt hcRay_pos
  -- The scalar quadratic collapses to the reduced value after clearing the denominator.
  field_simp [hcRay_ne] <;> ring

/-- The centered energy `Matrix.QuadraticError.energy G xStar x`
becomes the centered quadratic objective of `T = sqrt(Hk) * G * sqrt(Hk)` after transport by
`sqrt(Hk)⁻¹`. -/
theorem energy_eq_centeredObjective
    {G Hk : Matrix (Fin n) (Fin n) ℝ} {xStar x : EuclideanSpace ℝ (Fin n)}
    (hGpos : G.PosDef) (hHkpos : Hk.PosDef) :
    let S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Hk
    let T : Matrix (Fin n) (Fin n) ℝ := S * G * S
    let y : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin S⁻¹ (x - xStar)
    Matrix.QuadraticError.energy G xStar x = quadraticObjective T 0 0 y := by
  dsimp
  have hSunit := hHkpos.cfcSqrt.isUnit
  have hSdet := (Matrix.isUnit_iff_isUnit_det _).mp hSunit
  have hSsymm : (CFC.sqrt Hk).transpose = CFC.sqrt Hk := hHkpos.cfcSqrt.isSymm.eq
  let y : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin (CFC.sqrt Hk)⁻¹ (x - xStar)
  have hRecover :
      Matrix.toEuclideanLin (CFC.sqrt Hk) y = x - xStar := by
    -- Apply `sqrt(Hk)` back to the transported state and cancel the inverse.
    simpa [y, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp, WithLp.ofLp_sub, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hSdet, Matrix.one_mulVec]
  have hCore :
      dotProduct (x - xStar) (Matrix.toEuclideanLin G (x - xStar)) =
        y.ofLp ⬝ᵥ (((CFC.sqrt Hk) * G * CFC.sqrt Hk) *ᵥ y.ofLp) := by
    -- Move the outer `sqrt(Hk)` factor across the dot product to obtain the conjugated matrix.
    rw [← hRecover]
    calc
      dotProduct (Matrix.toEuclideanLin (CFC.sqrt Hk) y)
          (Matrix.toEuclideanLin G (Matrix.toEuclideanLin (CFC.sqrt Hk) y))
        = ((CFC.sqrt Hk) *ᵥ y.ofLp) ⬝ᵥ (G *ᵥ ((CFC.sqrt Hk) *ᵥ y.ofLp)) := by
            simp [y, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      _ = (((CFC.sqrt Hk) *ᵥ y.ofLp) ᵥ* G) ⬝ᵥ ((CFC.sqrt Hk) *ᵥ y.ofLp) := by
            rw [Matrix.dotProduct_mulVec]
      _ = (y.ofLp ᵥ* ((CFC.sqrt Hk).transpose * G)) ⬝ᵥ ((CFC.sqrt Hk) *ᵥ y.ofLp) := by
            rw [Matrix.vecMul_mulVec]
      _ = y.ofLp ⬝ᵥ ((((CFC.sqrt Hk).transpose * G) * CFC.sqrt Hk) *ᵥ y.ofLp) := by
            rw [← Matrix.dotProduct_mulVec]
            simp [Matrix.mulVec_mulVec, mul_assoc]
      _ = y.ofLp ⬝ᵥ (((CFC.sqrt Hk) * G * CFC.sqrt Hk) *ᵥ y.ofLp) := by
            rw [hSsymm]
  -- Rewrite the centered energy in the conjugated quadratic form.
  calc
    Matrix.QuadraticError.energy G xStar x
      = (1 / 2 : ℝ) * dotProduct (x - xStar) (Matrix.toEuclideanLin G (x - xStar)) := rfl
    _ = (1 / 2 : ℝ) * (y.ofLp ⬝ᵥ (((CFC.sqrt Hk) * G * CFC.sqrt Hk) *ᵥ y.ofLp)) := by
          rw [hCore]
    _ = quadraticObjective ((CFC.sqrt Hk) * G * CFC.sqrt Hk) 0 0 y := by
          simp [quadraticObjective_apply, mul_assoc]

/-- Transporting the Newton-like step by `sqrt(Hk)⁻¹`
identifies it with a steepest-descent step for the centered quadratic with Hessian
`sqrt(Hk) * G * sqrt(Hk)`. -/
theorem transport_step
    {G Hk : Matrix (Fin n) (Fin n) ℝ} {b xStar xk gk : EuclideanSpace ℝ (Fin n)} {c α : ℝ}
    (hMin : IsMinOn (quadraticObjective G b c) Set.univ xStar)
    (hGpos : G.PosDef)
    (hHkpos : Hk.PosDef)
    (hGrad : HasGradientAt (quadraticObjective G b c) gk xk) :
    let S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Hk
    let T : Matrix (Fin n) (Fin n) ℝ := S * G * S
    let yk : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin S⁻¹ (xk - xStar)
    Matrix.toEuclideanLin S⁻¹ (step Hk xk gk α - xStar) =
      GradientDescent.update (quadraticObjective T 0 0) α yk := by
  dsimp
  have hSunit := hHkpos.cfcSqrt.isUnit
  have hSdet := (Matrix.isUnit_iff_isUnit_det _).mp hSunit
  have hgk_eq :
      gk = Matrix.toEuclideanLin G (xk - xStar) :=
    Matrix.QuadraticError.gradient_eq_displacement_of_minimizer hMin hGpos hGrad
  have hTsymm : ((CFC.sqrt Hk) * G * CFC.sqrt Hk).IsSymm := by
    exact (hGpos.sqrtCongruence_posDef hHkpos).isSymm
  have hGradT :
      gradient (quadraticObjective ((CFC.sqrt Hk) * G * CFC.sqrt Hk) 0 0)
        (Matrix.toEuclideanLin (CFC.sqrt Hk)⁻¹ (xk - xStar)) =
        Matrix.toEuclideanLin (CFC.sqrt Hk) gk := by
    -- Compute the centered quadratic gradient at the transported state.
    rw [gradient_quadraticObjective ((CFC.sqrt Hk) * G * CFC.sqrt Hk) 0 0 hTsymm]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp, WithLp.ofLp_sub, hgk_eq, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hSdet, Matrix.one_mulVec]
  have hMul :
      Matrix.toEuclideanLin (CFC.sqrt Hk)⁻¹ (Matrix.toEuclideanLin Hk gk) =
        Matrix.toEuclideanLin (CFC.sqrt Hk) gk := by
    -- Cancel one `sqrt(Hk)` factor from `Hk = sqrt(Hk) * sqrt(Hk)`.
    have hSq : CFC.sqrt Hk * CFC.sqrt Hk = Hk := by
      simpa [pow_two] using CFC.sq_sqrt Hk hHkpos.posSemidef.nonneg
    calc
      Matrix.toEuclideanLin (CFC.sqrt Hk)⁻¹ (Matrix.toEuclideanLin Hk gk)
        = Matrix.toEuclideanLin (((CFC.sqrt Hk)⁻¹) * Hk) gk := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
              WithLp.ofLp_toLp, WithLp.ofLp_sub, Matrix.mulVec_mulVec]
      _ = Matrix.toEuclideanLin (CFC.sqrt Hk) gk := by
            have hMatrix : (CFC.sqrt Hk)⁻¹ * Hk = CFC.sqrt Hk := by
              calc
                (CFC.sqrt Hk)⁻¹ * Hk = (CFC.sqrt Hk)⁻¹ * (CFC.sqrt Hk * CFC.sqrt Hk) := by
                  rw [hSq]
                _ = CFC.sqrt Hk := by
                  rw [← mul_assoc, Matrix.nonsing_inv_mul _ hSdet, one_mul]
            rw [hMatrix]
  -- Push `sqrt(Hk)⁻¹` through the Newton-like update and then rewrite the centered gradient.
  calc
    Matrix.toEuclideanLin (CFC.sqrt Hk)⁻¹ (step Hk xk gk α - xStar)
      = Matrix.toEuclideanLin (CFC.sqrt Hk)⁻¹
          ((xk - xStar) - α • Matrix.toEuclideanLin Hk gk) := by
            simp [step, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    _ = Matrix.toEuclideanLin (CFC.sqrt Hk)⁻¹ (xk - xStar) -
          α • Matrix.toEuclideanLin (CFC.sqrt Hk)⁻¹ (Matrix.toEuclideanLin Hk gk) := by
            rw [LinearMap.map_sub, LinearMap.map_smul]
    _ = Matrix.toEuclideanLin (CFC.sqrt Hk)⁻¹ (xk - xStar) -
          α • Matrix.toEuclideanLin (CFC.sqrt Hk) gk := by
            rw [hMul]
    _ = GradientDescent.update
          (quadraticObjective ((CFC.sqrt Hk) * G * CFC.sqrt Hk) 0 0)
          α (Matrix.toEuclideanLin (CFC.sqrt Hk)⁻¹ (xk - xStar)) := by
            rw [GradientDescent.update_eq_sub_smul_gradient, hGradT]

/-- Exact line search on the Newton-like ray transports to
exact line search on the centered steepest-descent ray after conjugation by `sqrt(Hk)⁻¹`. -/
theorem transport_exactStep
    {G Hk : Matrix (Fin n) (Fin n) ℝ} {b xStar xk gk : EuclideanSpace ℝ (Fin n)} {c α : ℝ}
    (hMin : IsMinOn (quadraticObjective G b c) Set.univ xStar)
    (hGpos : G.PosDef)
    (hHkpos : Hk.PosDef)
    (hGrad : HasGradientAt (quadraticObjective G b c) gk xk)
    (hExactLineSearch :
      IsExactStep (quadraticObjective G b c) Hk xk gk α) :
    let S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Hk
    let T : Matrix (Fin n) (Fin n) ℝ := S * G * S
    let yk : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin S⁻¹ (xk - xStar)
    IsExactLineSearchStepOnNonnegativeRay
      (quadraticObjective T 0 0)
      yk
      (GradientDescent.direction (quadraticObjective T 0 0) yk)
      α := by
  dsimp
  have hPointTransport (β : ℝ) :
      Matrix.QuadraticError.gap G b c xStar (step Hk xk gk β) =
        quadraticObjective ((CFC.sqrt Hk) * G * CFC.sqrt Hk) 0 0
          (GradientDescent.update
            (quadraticObjective ((CFC.sqrt Hk) * G * CFC.sqrt Hk) 0 0)
            β (Matrix.toEuclideanLin (CFC.sqrt Hk)⁻¹ (xk - xStar))) := by
    -- Rewrite the objective gap through the transported centered energy and the transported step.
    rw [Matrix.QuadraticError.gap_eq_energy_of_minimizer hMin hGpos]
    rw [energy_eq_centeredObjective
      (G := G) (Hk := Hk) (xStar := xStar)
      (x := step Hk xk gk β) hGpos hHkpos]
    rw [transport_step
      (G := G) (Hk := Hk) (b := b) (xStar := xStar) (xk := xk) (gk := gk) (c := c)
      (α := β) hMin hGpos hHkpos hGrad]
  refine (isExactLineSearchStepOnNonnegativeRay_iff _ _ _ _).2 ?_
  refine ⟨hExactLineSearch.nonneg, ?_⟩
  intro β hβ
  have hOpt :=
    sub_le_sub_right (hExactLineSearch.optimal hβ) (quadraticObjective G b c xStar)
  -- Subtract the minimizer value and rewrite both sides in the centered coordinates.
  have hGapOpt :
      Matrix.QuadraticError.gap G b c xStar (step Hk xk gk α) ≤
        Matrix.QuadraticError.gap G b c xStar (step Hk xk gk β) := by
    simpa only [Matrix.QuadraticError.gap, step_eq_add_smul_direction,
      LineSearch.profile_apply] using hOpt
  rw [hPointTransport α, hPointTransport β] at hGapOpt
  simpa only [LineSearch.profile_apply, GradientDescent.update_apply] using hGapOpt

/-- For a positive-definite quadratic with minimizer `xStar`, an exact nonnegative-ray step
in the direction `-Hk gk` with positive-definite `Hk` contracts the objective gap by the
Kantorovich factor of the attained real spectral endpoints of `Hk * G`. -/
theorem gap_step_le
    {G Hk : Matrix (Fin n) (Fin n) ℝ} {b xStar xk xk1 gk : EuclideanSpace ℝ (Fin n)} {c αk lambda1 lambdaN : ℝ}
    (hMin : IsMinOn (quadraticObjective G b c) Set.univ xStar)
    (hGpos : G.PosDef)
    (hHkpos : Hk.PosDef)
    (hGrad : HasGradientAt (quadraticObjective G b c) gk xk)
    (hStep : xk1 = step Hk xk gk αk)
    (hExactLineSearch :
      IsExactStep (quadraticObjective G b c) Hk xk gk αk)
    (hlambda1 : lambda1 ∈ spectrum ℝ (Hk * G))
    (hlambdaN : lambdaN ∈ spectrum ℝ (Hk * G))
    (hSpectrum : spectrum ℝ (Hk * G) ⊆ Set.Icc lambdaN lambda1)
    (hlambdaN_pos : 0 < lambdaN) :
    Matrix.QuadraticError.gap G b c xStar xk1 ≤
      GradientDescent.Quadratic.contractionFactor lambda1 lambdaN *
        Matrix.QuadraticError.gap G b c xStar xk := by
  have hGapEq :
      Matrix.QuadraticError.gap G b c xStar xk =
        (1 / 2 : ℝ) * dotProduct gk (Matrix.toEuclideanLin G⁻¹ gk) :=
    Matrix.QuadraticError.gap_eq_half_inverse_gradient_form hMin hGpos hGrad
  by_cases hgk0 : gk = 0
  · have hxk1 : xk1 = xk := by
      -- A zero gradient makes the Newton-like point coincide with the current iterate.
      simpa [hStep, step, hgk0]
    have hGap0 : Matrix.QuadraticError.gap G b c xStar xk = 0 := by
      rw [hGapEq]
      simp [hgk0]
    simpa [hxk1, hGap0, GradientDescent.Quadratic.contractionFactor]
  · let u : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin Hk gk
    let S : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt Hk
    let T : Matrix (Fin n) (Fin n) ℝ := S * G * S
    let yk : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin S⁻¹ (xk - xStar)
    let yk1 : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin S⁻¹ (xk1 - xStar)
    have hSdet : IsUnit S.det :=
      (Matrix.isUnit_iff_isUnit_det S).mp hHkpos.cfcSqrt.isUnit
    have hTpos : T.PosDef := by
      -- Positive definiteness is preserved by the square-root conjugation.
      simpa [S, T] using Matrix.PosDef.sqrtCongruence_posDef (G := G) (Hk := Hk) hGpos hHkpos
    have hEndpoints :
        IsGreatest (Set.range (hTpos.isHermitian.eigenvalues)) lambda1 ∧
          IsLeast (Set.range (hTpos.isHermitian.eigenvalues)) lambdaN := by
      -- Transport the spectrum interval on `Hk * G` to the centered representative `T`.
      simpa [S, T] using
        Matrix.PosDef.sqrtCongruence_eigenvalue_extrema
          (G := G) (Hk := Hk) hHkpos hTpos hlambda1 hlambdaN hSpectrum
    have hxk_ne : xk - xStar ≠ 0 := by
      -- A nonzero gradient forces a nonzero displacement from the minimizer.
      intro hZero
      apply hgk0
      simpa [Matrix.QuadraticError.gradient_eq_displacement_of_minimizer hMin hGpos hGrad, hZero]
    have hyk_ne : yk ≠ 0 := by
      -- Transporting by the invertible square root preserves nonzeroness.
      intro hZero
      have hRecover := congrArg (Matrix.toEuclideanLin S) hZero
      apply hxk_ne
      simpa [yk, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        WithLp.ofLp_toLp, WithLp.ofLp_sub, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hSdet, Matrix.one_mulVec] using hRecover
    have hStepT :
        yk1 = GradientDescent.update (quadraticObjective T 0 0) αk yk := by
      -- The preconditioned update is exactly the centered steepest-descent step.
      change Matrix.toEuclideanLin S⁻¹ (xk1 - xStar) =
        GradientDescent.update (quadraticObjective T 0 0) αk yk
      rw [hStep]
      simpa [S, T, yk] using
        transport_step
          (G := G) (Hk := Hk) (b := b) (xStar := xStar) (xk := xk) (gk := gk) (c := c)
          (α := αk) hMin hGpos hHkpos hGrad
    have hExactT :
        IsExactLineSearchStepOnNonnegativeRay
          (quadraticObjective T 0 0)
          yk
          (GradientDescent.direction (quadraticObjective T 0 0) yk)
          αk := by
      -- The exact line-search predicate is invariant under the centered transport.
      simpa [S, T, yk] using
        transport_exactStep
          (G := G) (Hk := Hk) (b := b) (xStar := xStar) (xk := xk) (gk := gk) (c := c)
          (α := αk) hMin hGpos hHkpos hGrad hExactLineSearch
    have hGapXk :
        Matrix.QuadraticError.gap G b c xStar xk = quadraticObjective T 0 0 yk := by
      -- Rewrite the current gap as the centered quadratic objective.
      rw [Matrix.QuadraticError.gap_eq_energy_of_minimizer hMin hGpos]
      simpa [S, T, yk] using
        energy_eq_centeredObjective
          (G := G) (Hk := Hk) (xStar := xStar) (x := xk) hGpos hHkpos
    have hGapXk1 :
        Matrix.QuadraticError.gap G b c xStar xk1 = quadraticObjective T 0 0 yk1 := by
      -- The accepted next gap has the same centered representation.
      rw [Matrix.QuadraticError.gap_eq_energy_of_minimizer hMin hGpos]
      simpa [S, T, yk1] using
        energy_eq_centeredObjective
          (G := G) (Hk := Hk) (xStar := xStar) (x := xk1) hGpos hHkpos
    have hCentered :
        quadraticObjective T 0 0 yk1 ≤
          GradientDescent.Quadratic.contractionFactor lambda1 lambdaN *
            quadraticObjective T 0 0 yk := by
      exact GradientDescent.Quadratic.objective_step_le
        (T := T) hTpos hStepT hExactT hyk_ne hEndpoints.1 hEndpoints.2 hlambdaN_pos
    rw [hGapXk1, hGapXk]
    exact hCentered

/-- When the current objective gap is positive, the ratio of successive gaps for an exact
preconditioned step is bounded by the Kantorovich factor of the attained real spectral
endpoints of the positive-definite preconditioner times the positive-definite Hessian. -/
theorem gap_ratio_le
    {G Hk : Matrix (Fin n) (Fin n) ℝ} {b xStar xk xk1 gk : EuclideanSpace ℝ (Fin n)} {c αk lambda1 lambdaN : ℝ}
    (hMin : IsMinOn (quadraticObjective G b c) Set.univ xStar)
    (hGpos : G.PosDef)
    (hHkpos : Hk.PosDef)
    (hGrad : HasGradientAt (quadraticObjective G b c) gk xk)
    (hStep : xk1 = step Hk xk gk αk)
    (hExactLineSearch :
      IsExactStep (quadraticObjective G b c) Hk xk gk αk)
    (hSuboptimality : 0 < Matrix.QuadraticError.gap G b c xStar xk)
    (hlambda1 : lambda1 ∈ spectrum ℝ (Hk * G))
    (hlambdaN : lambdaN ∈ spectrum ℝ (Hk * G))
    (hSpectrum : spectrum ℝ (Hk * G) ⊆ Set.Icc lambdaN lambda1)
    (hlambdaN_pos : 0 < lambdaN) :
    Matrix.QuadraticError.gap G b c xStar xk1 / Matrix.QuadraticError.gap G b c xStar xk ≤
      GradientDescent.Quadratic.contractionFactor lambda1 lambdaN := by
  -- Divide the one-step gap contraction by the positive current gap.
  refine (div_le_iff₀ hSuboptimality).2 ?_
  simpa [mul_comm] using gap_step_le
    hMin hGpos hHkpos hGrad hStep hExactLineSearch hlambda1 hlambdaN hSpectrum hlambdaN_pos

/-- An exact nonnegative-ray step with a positive-definite preconditioner contracts the
displacement energy about the minimizer of a positive-definite quadratic by the
Kantorovich factor of the attained real spectral endpoints of preconditioner times Hessian. -/
theorem energy_step_le
    {G Hk : Matrix (Fin n) (Fin n) ℝ} {b xStar xk xk1 gk : EuclideanSpace ℝ (Fin n)} {c αk lambda1 lambdaN : ℝ}
    (hMin : IsMinOn (quadraticObjective G b c) Set.univ xStar)
    (hGpos : G.PosDef)
    (hHkpos : Hk.PosDef)
    (hGrad : HasGradientAt (quadraticObjective G b c) gk xk)
    (hStep : xk1 = step Hk xk gk αk)
    (hExactLineSearch :
      IsExactStep (quadraticObjective G b c) Hk xk gk αk)
    (hlambda1 : lambda1 ∈ spectrum ℝ (Hk * G))
    (hlambdaN : lambdaN ∈ spectrum ℝ (Hk * G))
    (hSpectrum : spectrum ℝ (Hk * G) ⊆ Set.Icc lambdaN lambda1)
    (hlambdaN_pos : 0 < lambdaN) :
    Matrix.QuadraticError.energy G xStar xk1 ≤
      GradientDescent.Quadratic.contractionFactor lambda1 lambdaN * Matrix.QuadraticError.energy G xStar xk := by
  -- Rewrite both energies as objective gaps at the minimizer and reuse the main contraction.
  rw [← Matrix.QuadraticError.gap_eq_energy_of_minimizer hMin hGpos (x := xk1)]
  rw [← Matrix.QuadraticError.gap_eq_energy_of_minimizer hMin hGpos (x := xk)]
  exact gap_step_le
    hMin hGpos hHkpos hGrad hStep hExactLineSearch hlambda1 hlambdaN hSpectrum hlambdaN_pos

end

end GradientDescent.PreconditionedQuadratic
