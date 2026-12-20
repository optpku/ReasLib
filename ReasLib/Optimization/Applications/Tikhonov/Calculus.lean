/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian
public import ReasLib.Optimization.Applications.Tikhonov.Quadratic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Derivatives of the Tikhonov functional

On real Hilbert spaces, this module studies the functional
`‖Kf - g‖² / 2 + α ‖f‖² / 2` for a bounded linear operator `K`.
Its restriction to an affine line is a quadratic in the line parameter.
The Fréchet derivative is represented by the gradient
`(K* K + α I)f - K* g`, where `K*` is the adjoint. The Hessian is
the constant operator `K* K + α I`.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 2.
-/

public section

noncomputable section

universe u v

variable {H1 : Type u} [NormedAddCommGroup H1] [InnerProductSpace ℝ H1]

/-- The quadratic penalty of the half-scaled identity at `x` equals half the squared norm. -/
lemma halfScaledId_inner_eq_half_normSq (x : H1) :
    inner ℝ ((((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ H1) x)) x = ‖x‖ ^ 2 / 2 := by
  rw [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_self_left]
  ring

namespace ContinuousLinearMap

variable [CompleteSpace H1]
variable {H2 : Type v} [NormedAddCommGroup H2] [InnerProductSpace ℝ H2] [CompleteSpace H2]

/-- Expanding `‖x + τ • y‖ ^ 2` gives the constant, linear, and quadratic terms in `τ`. -/
private lemma norm_sq_add_smul_expansion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (τ : ℝ) :
    ‖x + τ • y‖ ^ 2 = ‖x‖ ^ 2 + τ * (inner ℝ x y + inner ℝ y x) + τ ^ 2 * ‖y‖ ^ 2 := by
  -- Expand the square through the inner product and collect the scalar factors.
  calc
    ‖x + τ • y‖ ^ 2 = inner ℝ (x + τ • y) (x + τ • y) := by
      rw [real_inner_self_eq_norm_sq]
    _ = inner ℝ x x + inner ℝ x (τ • y) + (inner ℝ (τ • y) x + inner ℝ (τ • y) (τ • y)) := by
      rw [inner_add_left, inner_add_right, inner_add_right]
    _ = ‖x‖ ^ 2 + τ * (inner ℝ x y + inner ℝ y x) + τ ^ 2 * ‖y‖ ^ 2 := by
      rw [real_inner_self_eq_norm_sq, real_inner_smul_right, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
      ring

/-- The Fréchet derivative of the half-identity Tikhonov functional at `f` is the
residual pairing composed with `K` plus the pairing with `f` weighted by `α`. -/
lemma hasFDerivAt_tikhonovFunctional_half_id (K : H1 →L[ℝ] H2) (g : H2) (α : ℝ) (f : H1) :
    HasFDerivAt
      (K.tikhonovFunctional ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ H1) g α)
      (((innerSL ℝ (K f - g)).comp K) + α • innerSL ℝ f) f := by
  let Jres : H1 → ℝ := fun x ↦ ‖K x - g‖ ^ 2 / 2
  let Jpen : H1 → ℝ := fun x ↦ α * inner ℝ ((((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ H1) x)) x
  have hresSq :
      HasFDerivAt (fun x : H1 ↦ ‖K x - g‖ ^ 2)
        (2 • (innerSL ℝ (K f - g)).comp K) f := by
    -- Differentiate the residual term by chaining `x ↦ K x - g` with `‖·‖ ^ 2`.
    simpa using (K.hasFDerivAt.sub_const g).norm_sq
  have hres : HasFDerivAt Jres (((innerSL ℝ (K f - g)).comp K)) f := by
    -- Divide the squared residual by `2` after differentiating.
    have hresHalf :
        HasFDerivAt (fun x : H1 ↦ ‖K x - g‖ ^ 2 * (1 / 2 : ℝ))
          (((1 / 2 : ℝ)) • (2 • (innerSL ℝ (K f - g)).comp K)) f :=
      hresSq.mul_const (1 / 2 : ℝ)
    have hresHalf' :
        HasFDerivAt (fun x : H1 ↦ ‖K x - g‖ ^ 2 * (1 / 2 : ℝ))
          (((innerSL ℝ (K f - g)).comp K)) f :=
      hresHalf.congr_fderiv <| by
        ext h
        simp [innerSL_apply_apply]
    refine hresHalf'.congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun x => by
      simp [Jres, div_eq_mul_inv]
  have hpenNorm :
      HasFDerivAt (fun x : H1 ↦ ‖x‖ ^ 2) (2 • innerSL ℝ f) f := by
    -- The penalty term is reduced to the derivative of `‖x‖ ^ 2`.
    simpa using (hasStrictFDerivAt_norm_sq f).hasFDerivAt
  have hpenAlpha :
      HasFDerivAt (fun x : H1 ↦ α * ‖x‖ ^ 2) (α • (2 • innerSL ℝ f)) f := by
    simpa using hpenNorm.const_mul α
  have hpen : HasFDerivAt Jpen (α • innerSL ℝ f) f := by
    -- Normalize the penalty before differentiating, then simplify the resulting scalar factor.
    have hpenHalf :
        HasFDerivAt (fun x : H1 ↦ α * ‖x‖ ^ 2 * (1 / 2 : ℝ))
          (((1 / 2 : ℝ)) • (α • (2 • innerSL ℝ f))) f :=
      hpenAlpha.mul_const (1 / 2 : ℝ)
    have hpenHalf' :
        HasFDerivAt (fun x : H1 ↦ α * ‖x‖ ^ 2 * (1 / 2 : ℝ))
          (α • innerSL ℝ f) f :=
      hpenHalf.congr_fderiv <| by
        ext h
        simp [innerSL_apply_apply]
        ring_nf
    refine hpenHalf'.congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun x => by
      change α * inner ℝ ((((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ H1) x)) x =
        α * ‖x‖ ^ 2 * (1 / 2 : ℝ)
      rw [halfScaledId_inner_eq_half_normSq]
      ring
  -- Combine the differentiated residual and penalty pieces.
  have hsum :
      HasFDerivAt
        ((fun x : H1 ↦ ‖K x - g‖ ^ 2 / 2) +
          fun x ↦ α * inner ℝ ((((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ H1) x)) x)
        (((innerSL ℝ (K f - g)).comp K) + α • innerSL ℝ f) f :=
    hres.add hpen
  have hsum' : HasFDerivAt
      (fun x : H1 ↦
        ‖K x - g‖ ^ 2 / 2 +
          α * inner ℝ ((((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ H1) x)) x)
      (((innerSL ℝ (K f - g)).comp K) + α • innerSL ℝ f) f := by
    refine hsum.congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun x => by
      rfl
  refine hsum'.congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall fun x => by
    rw [ContinuousLinearMap.tikhonovFunctional_def]

/-- Pairing the normal-operator expression minus the adjoint data term with `h`
gives the sum of the residual and weighted penalty pairings. -/
private lemma tikhonov_half_id_operator_inner (K : H1 →L[ℝ] H2) (g : H2) (α : ℝ) (f h : H1) :
    inner ℝ (((K.adjoint.comp K + α • ContinuousLinearMap.id ℝ H1) f - K.adjoint g)) h =
      inner ℝ (K f - g) (K h) + α * inner ℝ f h := by
  -- Move the adjoint across the inner product to recover the directional formula.
  calc
    inner ℝ (((K.adjoint.comp K + α • ContinuousLinearMap.id ℝ H1) f - K.adjoint g)) h
        = inner ℝ (((K.adjoint.comp K + α • ContinuousLinearMap.id ℝ H1) f)) h -
            inner ℝ (K.adjoint g) h := by
          rw [inner_sub_left]
    _ = inner ℝ ((K.adjoint.comp K) f) h +
          inner ℝ ((α • ContinuousLinearMap.id ℝ H1) f) h -
            inner ℝ (K.adjoint g) h := by
          rw [add_apply, inner_add_left]
    _ = inner ℝ (K f) (K h) + α * inner ℝ f h - inner ℝ g (K h) := by
          rw [ContinuousLinearMap.comp_apply, smul_apply,
            ContinuousLinearMap.id_apply, ContinuousLinearMap.adjoint_inner_left,
            ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left]
    _ = inner ℝ (K f - g) (K h) + α * inner ℝ f h := by
          rw [inner_sub_left]
          ring

/-- The sum of the residual and weighted penalty functionals is the Riesz
functional represented by the normal-operator expression minus the adjoint data term. -/
private lemma tikhonov_half_id_derivative_eq_toDual (K : H1 →L[ℝ] H2) (g : H2) (α : ℝ) (f : H1) :
    ((innerSL ℝ (K f - g)).comp K + α • innerSL ℝ f) =
      (InnerProductSpace.toDual ℝ H1)
        (((K.adjoint.comp K + α • ContinuousLinearMap.id ℝ H1) f) - K.adjoint g) := by
  -- Compare both linear functionals on an arbitrary direction.
  ext h
  rw [add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    innerSL_apply_apply, InnerProductSpace.toDual_apply_apply]
  exact (tikhonov_half_id_operator_inner K g α f h).symm

/-- The half-identity Tikhonov functional along `τ ↦ f + τ • h` is quadratic in
`τ`, with linear coefficient given by the symmetrized residual and penalty pairings. -/
theorem tikhonovFunctional_half_id_line_expansion (K : H1 →L[ℝ] H2) (g : H2) (α : ℝ)
    (f h : H1) (τ : ℝ) :
    K.tikhonovFunctional ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ H1) g α (f + τ • h) =
      (‖K f - g‖ ^ 2 + α * ‖f‖ ^ 2) / 2 +
        (τ / 2) *
          (inner ℝ (K f - g) (K h) + inner ℝ (K h) (K f - g) +
            α * inner ℝ f h + α * inner ℝ h f) +
        (τ ^ 2 / 2) * (‖K h‖ ^ 2 + α * ‖h‖ ^ 2) := by
  have hResidual :
      ‖K (f + τ • h) - g‖ ^ 2 =
        ‖K f - g‖ ^ 2 +
          τ * (inner ℝ (K f - g) (K h) + inner ℝ (K h) (K f - g)) +
          τ ^ 2 * ‖K h‖ ^ 2 := by
    have hMap : K (f + τ • h) - g = (K f - g) + τ • K h := by
      simp [sub_eq_add_neg, add_assoc, add_comm]
    rw [hMap, norm_sq_add_smul_expansion]
  -- Expand the residual and penalty squares separately, then collect coefficients.
  rw [ContinuousLinearMap.tikhonovFunctional_def, halfScaledId_inner_eq_half_normSq]
  rw [hResidual, norm_sq_add_smul_expansion (x := f) (y := h) τ]
  ring

/-- The derivative at zero of the half-identity Tikhonov functional along
`τ ↦ f + τ • h` is the residual pairing with `K h` plus `α * inner ℝ f h`. -/
theorem hasDerivAt_tikhonovFunctional_half_id_line_zero (K : H1 →L[ℝ] H2) (g : H2) (α : ℝ)
    (f h : H1) :
    HasDerivAt
      (fun τ : ℝ ↦ K.tikhonovFunctional ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ H1) g α
        (f + τ • h))
      (inner ℝ (K f - g) (K h) + α * inner ℝ f h) 0 := by
  have hline : HasDerivAt (fun τ : ℝ ↦ f + τ • h) h 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const h).const_add f)
  -- Compose the Fréchet derivative with the derivative of the affine line.
  have hcomp := (hasFDerivAt_tikhonovFunctional_half_id K g α f).comp_hasDerivAt_of_eq
    0 hline (by simp)
  simpa [Function.comp_def, ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_sub_left]
    using hcomp

/-- The Fréchet derivative of the half-identity Tikhonov functional at `f` is
the Riesz functional of `(K.adjoint.comp K + α • ContinuousLinearMap.id ℝ H1) f - K.adjoint g`. -/
theorem fderiv_tikhonovFunctional_half_id
    (K : H1 →L[ℝ] H2) (g : H2) (α : ℝ) (f : H1) :
    fderiv ℝ (K.tikhonovFunctional ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ H1) g α) f =
      (InnerProductSpace.toDual ℝ H1)
        (((K.adjoint.comp K + α • ContinuousLinearMap.id ℝ H1) f) - K.adjoint g) := by
  -- Rewrite the computed derivative into the operator-form Riesz functional.
  calc
    fderiv ℝ (K.tikhonovFunctional ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ H1) g α) f
      = ((innerSL ℝ (K f - g)).comp K + α • innerSL ℝ f) :=
        (hasFDerivAt_tikhonovFunctional_half_id K g α f).fderiv
    _ = (InnerProductSpace.toDual ℝ H1)
          (((K.adjoint.comp K + α • ContinuousLinearMap.id ℝ H1) f) - K.adjoint g) :=
        tikhonov_half_id_derivative_eq_toDual K g α f

/-- The gradient of the half-identity Tikhonov functional at `f` is
`(K.adjoint.comp K + α • ContinuousLinearMap.id ℝ H1) f - K.adjoint g`. -/
theorem gradient_tikhonovFunctional_half_id (K : H1 →L[ℝ] H2) (g : H2) (α : ℝ)
    (f : H1) :
    gradient (K.tikhonovFunctional ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ H1) g α) f =
      ((K.adjoint.comp K + α • ContinuousLinearMap.id ℝ H1) f - K.adjoint g) := by
  apply (InnerProductSpace.toDual ℝ H1).injective
  rw [toDual_gradient]
  exact fderiv_tikhonovFunctional_half_id K g α f

/-- The half-identity Tikhonov functional on real Hilbert spaces has constant
Hessian `K.adjoint.comp K + α • ContinuousLinearMap.id ℝ H1`. -/
theorem hessian_tikhonovFunctional_half_id (K : H1 →L[ℝ] H2) (g : H2) (α : ℝ)
    (f : H1) :
    hessian (K.tikhonovFunctional ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ H1) g α) f =
      K.adjoint.comp K + α • ContinuousLinearMap.id ℝ H1 := by
  let A : H1 →L[ℝ] H1 := K.adjoint.comp K + α • ContinuousLinearMap.id ℝ H1
  have hgradient :
      gradient (K.tikhonovFunctional ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ H1) g α) =
        fun x ↦ A x - K.adjoint g := by
    funext x
    exact gradient_tikhonovFunctional_half_id K g α x
  rw [hessian_def, hgradient]
  have hlinear : HasFDerivAt (⇑A) A f := A.hasFDerivAt
  exact (hlinear.sub_const (K.adjoint g)).fderiv

end ContinuousLinearMap
