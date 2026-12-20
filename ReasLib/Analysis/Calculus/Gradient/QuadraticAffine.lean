/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian
public import ReasLib.Analysis.Calculus.LineDeriv.Iterated
import ReasLib.Analysis.Calculus.Gradient.Add
import ReasLib.Analysis.Calculus.Gradient.Quadratic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Calculus of quadratic-affine objectives

The objective `x ↦ α + ⟪a, x⟫ + (1 / 2) ⟪A x, x⟫` is three times
continuously differentiable for every continuous linear operator `A`.
Its restriction to any affine line is a quadratic polynomial, so its third
directional derivative vanishes. On a complete real inner product space,
self-adjointness of `A` gives the gradient `x ↦ a + A x` and the constant
Hessian `A`.
-/

public section

noncomputable section

open InnerProductSpace
open scoped Gradient

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quadratic-affine objective `x ↦ α + ⟪a, x⟫ + (1 / 2) ⟪A x, x⟫` on `E`. -/
@[expose] def quadraticAffineObjective (α : ℝ) (a : E) (A : E →L[ℝ] E) : E → ℝ :=
  fun x ↦ α + inner ℝ a x + (1 / 2 : ℝ) * inner ℝ (A x) x

/-- Evaluating the quadratic-affine objective gives its defining formula. -/
@[simp]
theorem quadraticAffineObjective_apply (α : ℝ) (a : E) (A : E →L[ℝ] E) (x : E) :
    quadraticAffineObjective α a A x =
      α + inner ℝ a x + (1 / 2 : ℝ) * inner ℝ (A x) x :=
  rfl

/-- The zero-quadratic specialization of `quadraticAffineObjective` is the affine objective
`x ↦ α + ⟪a, x⟫`. -/
@[simp]
theorem quadraticAffineObjective_zero_operator (α : ℝ) (a : E) :
    quadraticAffineObjective α a (0 : E →L[ℝ] E) = fun x ↦ α + inner ℝ a x := by
  funext x
  simp [quadraticAffineObjective]

/-- Restricting the quadratic-affine objective to an affine line gives a scalar quadratic
polynomial with explicit constant, linear and quadratic coefficients. -/
theorem quadraticAffineObjective_directionalSlice_eq
    (α : ℝ) (a : E) (A : E →L[ℝ] E) (x u : E) :
    directionalSlice (quadraticAffineObjective α a A) x u =
      fun t : ℝ ↦
        quadraticAffineObjective α a A x +
          (inner ℝ a u + (1 / 2 : ℝ) * (inner ℝ (A x) u + inner ℝ (A u) x)) * t +
          ((1 / 2 : ℝ) * inner ℝ (A u) u) * t ^ (2 : ℕ) := by
  -- Expand the line slice and collect the constant, linear, and quadratic scalar terms.
  funext t
  simp [directionalSlice, quadraticAffineObjective, inner_add_right, inner_add_left,
    inner_smul_right, inner_smul_left, map_add, map_smul, pow_two]
  ring

/-- The third directional derivative of a quadratic-affine objective vanishes along every
affine line, since the restriction is a polynomial of degree at most two. -/
theorem quadraticAffineObjective_thirdDirectionalDerivative_eq_zero
    (α : ℝ) (a : E) (A : E →L[ℝ] E) (x u : E) :
    thirdDirectionalDerivative (quadraticAffineObjective α a A) x u = 0 := by
  let c0 : ℝ := quadraticAffineObjective α a A x
  let c1 : ℝ := inner ℝ a u + (1 / 2 : ℝ) * (inner ℝ (A x) u + inner ℝ (A u) x)
  let c2 : ℝ := (1 / 2 : ℝ) * inner ℝ (A u) u
  have hlin : ContDiffAt ℝ 3 (fun t : ℝ ↦ c1 * t) 0 := by
    -- The linear coefficient contributes a smooth affine term in the slice parameter.
    simpa using contDiffAt_const.mul contDiffAt_id
  have hquad : ContDiffAt ℝ 3 (fun t : ℝ ↦ c2 * t ^ (2 : ℕ)) 0 := by
    -- The quadratic coefficient contributes a smooth quadratic term in the slice parameter.
    simpa using contDiffAt_const.mul (contDiffAt_id.pow 2)
  have hlinThird : iteratedDeriv 3 (fun t : ℝ ↦ c1 * t) 0 = 0 := by
    -- A linear function has vanishing third iterated derivative.
    calc
      iteratedDeriv 3 (fun t : ℝ ↦ c1 * t) 0 = c1 * iteratedDeriv 3 (fun t : ℝ ↦ t) 0 := by
        simpa using
          (iteratedDeriv_const_mul_field (n := 3) (x := 0) (c := c1) (f := fun t : ℝ ↦ t))
      _ = 0 := by
        simp [iteratedDeriv_fun_id]
  have hquadThird : iteratedDeriv 3 (fun t : ℝ ↦ c2 * t ^ (2 : ℕ)) 0 = 0 := by
    -- A quadratic polynomial also has vanishing third iterated derivative.
    calc
      iteratedDeriv 3 (fun t : ℝ ↦ c2 * t ^ (2 : ℕ)) 0 =
          c2 * iteratedDeriv 3 (fun t : ℝ ↦ t ^ (2 : ℕ)) 0 := by
            exact iteratedDeriv_const_mul_field (n := 3) (x := 0) c2
              (fun t : ℝ ↦ t ^ (2 : ℕ))
      _ = 0 := by
        simp
  -- Rewrite the slice as a scalar quadratic polynomial and differentiate term by term.
  rw [thirdDirectionalDerivative, quadraticAffineObjective_directionalSlice_eq]
  change iteratedDeriv 3 (fun t : ℝ ↦ c0 + c1 * t + c2 * t ^ (2 : ℕ)) 0 = 0
  rw [iteratedDeriv_fun_add (contDiffAt_const.add hlin) hquad,
    iteratedDeriv_const_add (by decide : 0 < 3) c0, hlinThird, hquadThird, add_zero]

/-- Adding the scalar offset to the operator quadratic-affine functional gives the
Hessian-normalized objective. -/
private theorem quadraticAffineObjective_eq_const_add
    (α : ℝ) (a : E) (A : E →L[ℝ] E) :
    quadraticAffineObjective α a A =
      fun x ↦ α + ContinuousLinearMap.quadraticAffine ((1 / 2 : ℝ) • A) (-a) x := by
  funext x
  simp only [quadraticAffineObjective_apply, ContinuousLinearMap.quadraticAffine_apply,
    smul_apply, real_inner_smul_left, inner_neg_right, sub_neg_eq_add,
    real_inner_comm x a]
  ac_rfl

variable [CompleteSpace E]

/-- The gradient of the quadratic-affine objective is `x ↦ a + A x` when `A` is self-adjoint. -/
-- Proof sketch: differentiate the affine term and the quadratic form; self-adjointness identifies
-- the symmetrized Hessian contribution with `A`.
theorem quadraticAffineObjective_gradient_eq
    (α : ℝ) (a : E) (A : E →L[ℝ] E) (hA : IsSelfAdjoint A) :
    ∇ (quadraticAffineObjective α a A) = fun x ↦ a + A x := by
  apply gradient_eq
  intro x
  rw [quadraticAffineObjective_eq_const_add]
  have hadj : (((1 / 2 : ℝ) • A) : E →L[ℝ] E).adjoint = (1 / 2 : ℝ) • A := by
    change star ((1 / 2 : ℝ) • A) = (1 / 2 : ℝ) • A
    rw [star_smul, star_trivial, ContinuousLinearMap.star_eq_adjoint, hA.adjoint_eq]
  have hadd : (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • A = A := by
    rw [← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
  simpa only [hadj, hadd, sub_neg_eq_add, add_comm (A x) a] using
    (ContinuousLinearMap.quadraticAffine_hasGradientAt ((1 / 2 : ℝ) • A) (-a) x).const_add α

/-- The Hessian of the quadratic-affine objective is the constant operator `A` when `A` is
self-adjoint. -/
-- Proof sketch: differentiate `quadraticAffineObjective_gradient_eq`; the affine term vanishes and
-- the derivative of `x ↦ A x` is the constant operator `A`.
theorem quadraticAffineObjective_hessian_eq
    (α : ℝ) (a : E) (A : E →L[ℝ] E) (hA : IsSelfAdjoint A) (x : E) :
    hessian (quadraticAffineObjective α a A) x = A := by
  have hgradDeriv : HasFDerivAt (∇ (quadraticAffineObjective α a A)) A x := by
    -- Rewrite the gradient to the affine map `y ↦ a + A y`, whose derivative is exactly `A`.
    simpa [quadraticAffineObjective_gradient_eq α a A hA] using (A.hasFDerivAt.const_add a)
  -- The Hessian is the derivative of the gradient.
  simpa only [hessian_def] using hgradDeriv.fderiv

omit [CompleteSpace E] in
/-- The quadratic-affine objective is `C³` on the whole space for every bounded operator. -/
lemma quadraticAffineObjective_contDiff
    (α : ℝ) (a : E) (A : E →L[ℝ] E) :
    ContDiff ℝ 3 (quadraticAffineObjective α a A) := by
  have hAffine : ContDiff ℝ 3 (fun x : E ↦ inner ℝ a x) := by
    -- The affine functional is smooth.
    simpa using (innerSL ℝ a).contDiff
  have hQuad : ContDiff ℝ 3 (fun x : E ↦ inner ℝ (A x) x) := by
    -- The quadratic term is the inner product of two smooth maps.
    simpa using ContDiff.inner ℝ A.contDiff contDiff_id
  have hSum : ContDiff ℝ 3
      (fun x : E ↦ inner ℝ a x + (1 / 2 : ℝ) • inner ℝ (A x) x) := by
    -- Combine the affine and quadratic smooth pieces.
    simpa [Pi.add_apply, add_assoc] using hAffine.add (hQuad.const_smul (1 / 2 : ℝ))
  have hShifted : ContDiff ℝ 3
      (fun x : E ↦ α + (inner ℝ a x + (1 / 2 : ℝ) • inner ℝ (A x) x)) :=
    contDiff_const.add hSum
  -- Rewrite back to the source-facing objective.
  convert hShifted using 1
  funext x
  simp [quadraticAffineObjective, add_assoc, smul_eq_mul]
