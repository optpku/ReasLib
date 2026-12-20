/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Diagonal
import ReasLib.Analysis.Calculus.Gradient.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Shifted Poisson objective

The objective clips the observations at zero, shifts the logarithm arguments and their
weights, and adds a quadratic penalty. At points with strictly positive shifted predictions,
its gradient applies the transpose of the forward matrix to the clipped residuals divided
coordinatewise by the shifted predictions, then adds the penalty gradient.

The Hessian is `Kᵀ D(f) K + α I`, where the diagonal entries of `D(f)` are the shifted
clipped observations divided by the squares of the corresponding shifted predictions.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 9.
-/

public section

noncomputable section

open scoped BigOperators InnerProduct

namespace PoissonInverse

/-- The shifted Poisson negative log-likelihood with clipped data `max (d i) 0`.
The shift `σ2` is added once to the sum of the linear predictions and enters both
the log arguments and their weights. The quadratic penalty is `(α / 2) * ‖f‖ ^ 2`. -/
def shiftedObjective (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (σ2 α : ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  fun f ↦
    ((∑ i : Fin n, Matrix.toEuclideanLin K f i) + σ2) -
      (∑ i : Fin n, (max (d i) 0 + σ2) * Real.log (Matrix.toEuclideanLin K f i + σ2)) +
        (α / 2) * ‖f‖ ^ 2

/-- Evaluating the shifted Poisson objective gives the sum of the predictions plus
one additive shift, minus the weighted log terms, plus the quadratic penalty. -/
theorem shiftedObjective_apply (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (σ2 α : ℝ) (f : EuclideanSpace ℝ (Fin n)) :
    shiftedObjective n K d σ2 α f =
      ((∑ i : Fin n, Matrix.toEuclideanLin K f i) + σ2) -
        (∑ i : Fin n, (max (d i) 0 + σ2) * Real.log (Matrix.toEuclideanLin K f i + σ2)) +
          (α / 2) * ‖f‖ ^ 2 := by
  simp [shiftedObjective]

/-- The curvature diagonal for the shifted Poisson likelihood has entries
`(max (d i) 0 + σ2) / ((Kf) i + σ2)^2`. -/
def shiftedHessianDiagonal (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (σ2 : ℝ) (f : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal
    (fun i ↦ (max (d i) 0 + σ2) / (Matrix.toEuclideanLin K f i + σ2) ^ 2)

/-- The curvature matrix is zero off the diagonal. Each diagonal entry is the
shifted clipped datum divided by the square of the shifted prediction. -/
theorem shiftedHessianDiagonal_apply (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (σ2 : ℝ) (f : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) :
    shiftedHessianDiagonal n K d σ2 f i j =
      if i = j then
        (max (d i) 0 + σ2) / (Matrix.toEuclideanLin K f i + σ2) ^ 2
      else 0 := by
  by_cases h : i = j
  · simp [shiftedHessianDiagonal, h]
  · simp [shiftedHessianDiagonal, h]

/-- The shifted Poisson-likelihood curvature family pulls back the diagonal
`D(f) = shiftedHessianDiagonal n K d σ2 f` along `K` and adds the quadratic
penalty matrix `α I`. The resulting matrix `Kᵀ D(f) K + α I` is defined at every `f`. -/
def shiftedHessianMatrix (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (σ2 α : ℝ) :
    EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
  fun f ↦
    K.transpose * shiftedHessianDiagonal n K d σ2 f * K +
      α • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- At every Euclidean point `f`, the shifted Poisson-likelihood curvature
matrix equals `Kᵀ D(f) K + α I`, where `D(f)` is the shifted curvature diagonal. -/
theorem shiftedHessianMatrix_apply (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (σ2 α : ℝ) (f : EuclideanSpace ℝ (Fin n)) :
    shiftedHessianMatrix n K d σ2 α f =
      K.transpose * shiftedHessianDiagonal n K d σ2 f * K +
        α • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  simp only [shiftedHessianMatrix]

/-- At positive shifted predictions, the Fréchet derivative in direction `h`
is the sum of the linear predictions of `h` weighted by the clipped residuals
divided by the shifted predictions, plus the quadratic penalty derivative. -/
theorem fderiv_shiftedObjective_apply (n : ℕ)
    (K : Matrix (Fin n) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n))
    (σ2 α : ℝ) (f h : EuclideanSpace ℝ (Fin n))
    (hpos : ∀ i : Fin n, 0 < Matrix.toEuclideanLin K f i + σ2) :
    fderiv ℝ (shiftedObjective n K d σ2 α) f h =
      (∑ i : Fin n,
        ((Matrix.toEuclideanLin K f i - max (d i) 0) /
            (Matrix.toEuclideanLin K f i + σ2)) *
          Matrix.toEuclideanLin K h i) +
      α * inner ℝ f h := by
  let coordCLM : Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun i ↦ (EuclideanSpace.proj i).comp (Matrix.toEuclideanLin K).toContinuousLinearMap
  let arg : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i x ↦ coordCLM i x + σ2
  let weight : Fin n → ℝ := fun i ↦ max (d i) 0 + σ2
  let coeff : Fin n → ℝ :=
    fun i ↦ (Matrix.toEuclideanLin K f i - max (d i) 0) / (Matrix.toEuclideanLin K f i + σ2)
  have harg :
      ∀ i : Fin n, HasFDerivAt (arg i) (coordCLM i) f := by
    intro i
    simpa [arg, coordCLM] using ((coordCLM i).hasFDerivAt.add_const σ2)
  have hterm :
      ∀ i : Fin n,
        HasFDerivAt
          (fun x : EuclideanSpace ℝ (Fin n) ↦ coordCLM i x - weight i * Real.log (arg i x))
          (coeff i • coordCLM i) f := by
    intro i
    have hlog :
        HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.log (arg i x))
          ((arg i f)⁻¹ • coordCLM i) f := by
      exact (harg i).log (by simpa [arg, coordCLM] using (hpos i).ne')
    have hscaled :
        HasFDerivAt
          (fun x : EuclideanSpace ℝ (Fin n) ↦ weight i * Real.log (arg i x))
          (weight i • ((arg i f)⁻¹ • coordCLM i)) f := by
      simpa [weight] using hlog.const_mul (weight i)
    have hsub :
        HasFDerivAt
          (fun x : EuclideanSpace ℝ (Fin n) ↦ coordCLM i x - weight i * Real.log (arg i x))
          (coordCLM i - weight i • ((arg i f)⁻¹ • coordCLM i)) f :=
      (coordCLM i).hasFDerivAt.sub hscaled
    have hderiv :
        coordCLM i - weight i • ((arg i f)⁻¹ • coordCLM i) = coeff i • coordCLM i := by
      apply ContinuousLinearMap.ext
      intro x
      let predicted := Matrix.toEuclideanLin K f i
      let direction := Matrix.toEuclideanLin K x i
      let clipped := max (d i) 0
      have hne : predicted + σ2 ≠ 0 := (hpos i).ne'
      have hcancel : (predicted + σ2) * (predicted + σ2)⁻¹ = 1 := mul_inv_cancel₀ hne
      change direction - (clipped + σ2) * ((predicted + σ2)⁻¹ * direction) =
        (predicted - clipped) / (predicted + σ2) * direction
      calc
        _ = (predicted + σ2) * (predicted + σ2)⁻¹ * direction -
            (clipped + σ2) * ((predicted + σ2)⁻¹ * direction) := by rw [hcancel, one_mul]
        _ = _ := by
          rw [div_eq_mul_inv]
          ring
    simpa [hderiv] using hsub
  have hsum :
      HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          ∑ i : Fin n, (coordCLM i x - weight i * Real.log (arg i x)))
        (∑ i : Fin n, coeff i • coordCLM i) f := by
    exact HasFDerivAt.fun_sum fun i _ ↦ hterm i
  have hpenNorm :
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)
        (2 • innerSL ℝ f) f := by
    simpa using (hasStrictFDerivAt_norm_sq f).hasFDerivAt
  have hpenAlpha :
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ α * ‖x‖ ^ 2)
        (α • (2 • innerSL ℝ f)) f := by
    simpa using hpenNorm.const_mul α
  have hpen :
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ (α / 2) * ‖x‖ ^ 2)
        (α • innerSL ℝ f) f := by
    have hpenHalf :
        HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ α * ‖x‖ ^ 2 * (1 / 2 : ℝ))
          ((1 / 2 : ℝ) • (α • (2 • innerSL ℝ f))) f :=
      hpenAlpha.mul_const (1 / 2 : ℝ)
    have hpenHalf' :
        HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ α * ‖x‖ ^ 2 * (1 / 2 : ℝ))
          (α • innerSL ℝ f) f := by
      refine hpenHalf.congr_fderiv ?_
      ext x
      simp [innerSL_apply_apply]
      ring_nf
    refine hpenHalf'.congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun x => by
      ring
  have hJ :
      HasFDerivAt (shiftedObjective n K d σ2 α)
        ((∑ i : Fin n, coeff i • coordCLM i) + α • innerSL ℝ f) f := by
    refine ((hsum.add hpen).add_const σ2).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [shiftedObjective_apply]
      simp [arg, weight, coordCLM, EuclideanSpace.proj, Finset.sum_sub_distrib]
      ring
  rw [hJ.fderiv]
  simp [coordCLM, coeff, innerSL_apply_apply, EuclideanSpace.proj]

/-- At positive shifted predictions, the gradient is the transpose of `K`
applied to the clipped residuals divided by the shifted predictions, plus `α • f`. -/
theorem gradient_shiftedObjective (n : ℕ)
    (K : Matrix (Fin n) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n))
    (σ2 α : ℝ) (f : EuclideanSpace ℝ (Fin n))
    (hpos : ∀ i : Fin n, 0 < Matrix.toEuclideanLin K f i + σ2) :
    gradient (shiftedObjective n K d σ2 α) f =
      Matrix.toEuclideanLin K.transpose
        (WithLp.toLp 2
          (fun i ↦
            (Matrix.toEuclideanLin K f i - max (d i) 0) /
              (Matrix.toEuclideanLin K f i + σ2))) +
        α • f := by
  let coeff : Fin n → ℝ :=
    fun i ↦
      (Matrix.toEuclideanLin K f i - max (d i) 0) /
        (Matrix.toEuclideanLin K f i + σ2)
  have hAdj :
      LinearMap.adjoint (Matrix.toEuclideanLin K) = Matrix.toEuclideanLin K.transpose := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.toEuclideanLin_conjTranspose_eq_adjoint K).symm
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
  rw [toDual_gradient]
  ext h
  calc
    fderiv ℝ (shiftedObjective n K d σ2 α) f h
        = (∑ i : Fin n, coeff i * Matrix.toEuclideanLin K h i) + α * inner ℝ f h := by
            simpa [coeff] using
              fderiv_shiftedObjective_apply n K d σ2 α f h hpos
    _ = inner ℝ (WithLp.toLp 2 coeff) (Matrix.toEuclideanLin K h) + α * inner ℝ f h := by
          simp [coeff, PiLp.inner_apply, mul_comm]
    _ = inner ℝ (Matrix.toEuclideanLin K.transpose (WithLp.toLp 2 coeff)) h +
          α * inner ℝ f h := by
          rw [← hAdj]
          simpa using (congrArg
            (fun t ↦ t + α * inner ℝ f h)
            (LinearMap.adjoint_inner_left
              (A := Matrix.toEuclideanLin K) (x := h) (y := WithLp.toLp 2 coeff))).symm
    _ = inner ℝ
          (Matrix.toEuclideanLin K.transpose (WithLp.toLp 2 coeff) + α • f) h := by
          rw [inner_add_left, real_inner_smul_left]

/-- At positive shifted predictions, the Hessian acts as the curvature diagonal
transported by `K` and its transpose, plus `α` times the identity. -/
theorem hessian_shiftedObjective_apply (n : ℕ)
    (K : Matrix (Fin n) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n))
    (σ2 α : ℝ) (f h : EuclideanSpace ℝ (Fin n))
    (hpos : ∀ i : Fin n, 0 < Matrix.toEuclideanLin K f i + σ2) :
    hessian (shiftedObjective n K d σ2 α) f h =
      Matrix.toEuclideanLin
        (K.transpose * shiftedHessianDiagonal n K d σ2 f * K +
          α • (1 : Matrix (Fin n) (Fin n) ℝ)) h := by
  let J : EuclideanSpace ℝ (Fin n) → ℝ :=
    shiftedObjective n K d σ2 α
  let coordCLM : Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun i ↦ (EuclideanSpace.proj i).comp (Matrix.toEuclideanLin K).toContinuousLinearMap
  let arg : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i x ↦ coordCLM i x + σ2
  let weight : Fin n → ℝ := fun i ↦ max (d i) 0 + σ2
  let coeff : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun i x ↦ 1 - weight i * (arg i x)⁻¹
  let coeffPiDeriv :
      EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ((weight i) / (arg i f) ^ 2) • coordCLM i
  let coeffDeriv :
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap).comp coeffPiDeriv
  let hessMatrixOp : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin
      (K.transpose * shiftedHessianDiagonal n K d σ2 f * K +
        α • (1 : Matrix (Fin n) (Fin n) ℝ))).toContinuousLinearMap
  let gradRep : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦
      Matrix.toEuclideanLin K.transpose ((EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ coeff i x) +
        α • x
  have harg :
      ∀ i : Fin n, HasFDerivAt (arg i) (coordCLM i) f := by
    intro i
    simpa [arg, coordCLM] using ((coordCLM i).hasFDerivAt.add_const σ2)
  have hcoeff :
      ∀ i : Fin n,
        HasFDerivAt (coeff i) (((weight i) / (arg i f) ^ 2) • coordCLM i) f := by
    intro i
    have harg_ne : arg i f ≠ 0 := (hpos i).ne'
    have hinvRaw :
        HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ (arg i x)⁻¹)
          ((ContinuousLinearMap.toSpanSingleton ℝ (-((arg i f) ^ 2)⁻¹)).comp (coordCLM i)) f :=
      (hasFDerivAt_inv harg_ne).comp f (harg i)
    have hinv :
        HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ (arg i x)⁻¹)
          ((-((arg i f) ^ 2)⁻¹) • coordCLM i) f := by
      convert hinvRaw using 1
      ext x
      simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, mul_comm]
    have hscaled :
        HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ weight i * (arg i x)⁻¹)
          (weight i • (((-((arg i f) ^ 2)⁻¹)) • coordCLM i)) f := by
      simpa [smul_eq_mul] using hinv.const_mul (weight i)
    have hsub :
        HasFDerivAt (coeff i)
          ((0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) -
            weight i • (((-((arg i f) ^ 2)⁻¹)) • coordCLM i)) f := by
      have hsubRaw :
          HasFDerivAt
            (fun x : EuclideanSpace ℝ (Fin n) ↦ 1 - weight i * (arg i x)⁻¹)
            ((0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) -
              weight i • (((-((arg i f) ^ 2)⁻¹)) • coordCLM i)) f :=
        (hasFDerivAt_const (1 : ℝ) f).sub hscaled
      simpa [coeff] using hsubRaw
    have hderiv :
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) -
            weight i • (((-((arg i f) ^ 2)⁻¹)) • coordCLM i) =
          ((weight i) / (arg i f) ^ 2) • coordCLM i := by
      ext x
      simp [smul_eq_mul]
      ring_nf
    exact hsub.congr_fderiv hderiv
  have hcoeffPi :
      HasFDerivAt (fun x i ↦ coeff i x) coeffPiDeriv f := by
    simpa [coeffPiDeriv] using hasFDerivAt_pi.2 hcoeff
  have hcoeffVec :
      HasFDerivAt
        (fun x ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ coeff i x)
        coeffDeriv f := by
    exact
      ((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp f hcoeffPi)
  have hgradRep :
      HasFDerivAt gradRep hessMatrixOp f := by
    have hlinear :
        HasFDerivAt
          (fun x ↦
            Matrix.toEuclideanLin K.transpose
              ((EuclideanSpace.equiv (Fin n) ℝ).symm fun i ↦ coeff i x))
          (((Matrix.toEuclideanLin K.transpose).toContinuousLinearMap).comp coeffDeriv) f := by
      exact
        ((Matrix.toEuclideanLin K.transpose).toContinuousLinearMap.hasFDerivAt.comp f
          hcoeffVec)
    have halpha :
        HasFDerivAt
          (fun x : EuclideanSpace ℝ (Fin n) ↦ α • x)
          (α • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) f := by
      exact
        ((α • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))).hasFDerivAt :
          HasFDerivAt
            (fun x : EuclideanSpace ℝ (Fin n) ↦ α • x)
            (α • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) f)
    have hsum :
        HasFDerivAt gradRep
          (((Matrix.toEuclideanLin K.transpose).toContinuousLinearMap).comp coeffDeriv +
            α • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) f := by
      exact hlinear.add halpha
    have hOp :
        ((Matrix.toEuclideanLin K.transpose).toContinuousLinearMap).comp coeffDeriv +
            α • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) =
          hessMatrixOp := by
      apply ContinuousLinearMap.ext
      intro x
      apply WithLp.ofLp_injective 2
      change K.transpose.mulVec
          (fun i ↦ ((weight i) / (arg i f) ^ 2) * coordCLM i x) + α • x.ofLp =
        (K.transpose * shiftedHessianDiagonal n K d σ2 f * K +
          α • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec x.ofLp
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        mul_assoc K.transpose (shiftedHessianDiagonal n K d σ2 f) K,
        ← Matrix.mulVec_mulVec x.ofLp K.transpose (shiftedHessianDiagonal n K d σ2 f * K),
        ← Matrix.mulVec_mulVec x.ofLp (shiftedHessianDiagonal n K d σ2 f) K]
      refine congrArg (fun v ↦ K.transpose.mulVec v + α • x.ofLp) ?_
      funext i
      rw [shiftedHessianDiagonal, Matrix.mulVec_diagonal]
      rfl
    exact hsum.congr_fderiv hOp
  have hposNear :
      ∀ᶠ x : EuclideanSpace ℝ (Fin n) in nhds f, ∀ i : Fin n, 0 < arg i x := by
    refine Filter.eventually_all.2 ?_
    intro i
    exact (harg i).continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds (hpos i))
  have hlocalEq : gradient J =ᶠ[nhds f] gradRep := by
    refine hposNear.mono ?_
    intro x hx
    have hcoeffEq :
        (fun i ↦ coeff i x) =
          (fun i ↦
            (Matrix.toEuclideanLin K x i - max (d i) 0) /
              (Matrix.toEuclideanLin K x i + σ2)) := by
      funext i
      have hne : Matrix.toEuclideanLin K x i + σ2 ≠ 0 := (hx i).ne'
      change 1 - (max (d i) 0 + σ2) * (Matrix.toEuclideanLin K x i + σ2)⁻¹ =
        (Matrix.toEuclideanLin K x i - max (d i) 0) /
          (Matrix.toEuclideanLin K x i + σ2)
      field_simp [hne]
      ring
    change gradient (shiftedObjective n K d σ2 α) x =
      Matrix.toEuclideanLin K.transpose (WithLp.toLp 2 (fun i ↦ coeff i x)) + α • x
    rw [gradient_shiftedObjective n K d σ2 α x hx, hcoeffEq]
  have hgrad : HasFDerivAt (gradient J) hessMatrixOp f :=
    hlocalEq.hasFDerivAt_iff.mpr hgradRep
  change hessian J f h = hessMatrixOp h
  rw [hessian_def, hgrad.fderiv]

/-- The quadratically penalized Poisson negative log-likelihood with observations
clipped at zero and shift `σ2` added to each linear prediction. The log arguments
are the shifted predictions and their weights are the shifted clipped observations. -/
def coordinateShiftedObjective (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (σ2 α : ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  fun f ↦
    (∑ i : Fin n, (Matrix.toEuclideanLin K f i + σ2)) -
      (∑ i : Fin n, (max (d i) 0 + σ2) * Real.log (Matrix.toEuclideanLin K f i + σ2)) +
        (α / 2) * ‖f‖ ^ 2

/-- The coordinate-shifted objective at `f` sums the shifted predictions, subtracts
the log terms weighted by the shifted clipped observations, and adds the quadratic penalty. -/
theorem coordinateShiftedObjective_apply (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (σ2 α : ℝ) (f : EuclideanSpace ℝ (Fin n)) :
    coordinateShiftedObjective n K d σ2 α f =
      (∑ i : Fin n, (Matrix.toEuclideanLin K f i + σ2)) -
        (∑ i : Fin n, (max (d i) 0 + σ2) * Real.log (Matrix.toEuclideanLin K f i + σ2)) +
          (α / 2) * ‖f‖ ^ 2 := by
  rfl

/-- Adding the shift to each of `n` linear predictions increases the objective
with one additive shift by the constant `((n : ℝ) - 1) * σ2`. -/
theorem coordinateShiftedObjective_eq_add_const (n : ℕ) (K : Matrix (Fin n) (Fin n) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) (σ2 α : ℝ) (f : EuclideanSpace ℝ (Fin n)) :
    coordinateShiftedObjective n K d σ2 α f =
      shiftedObjective n K d σ2 α f + ((n : ℝ) - 1) * σ2 := by
  rw [coordinateShiftedObjective_apply, shiftedObjective_apply, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem coordinateShiftedObjective_eq_fun_add_const (n : ℕ)
    (K : Matrix (Fin n) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n)) (σ2 α : ℝ) :
    coordinateShiftedObjective n K d σ2 α =
      fun f ↦ shiftedObjective n K d σ2 α f + ((n : ℝ) - 1) * σ2 :=
  funext (coordinateShiftedObjective_eq_add_const n K d σ2 α)

/-- At positive shifted predictions, the Fréchet derivative of the coordinate-shifted
objective in direction `h` sums the predictions of `h` weighted by the clipped residual
ratios and adds `α * inner ℝ f h`. -/
theorem fderiv_coordinateShiftedObjective_apply (n : ℕ)
    (K : Matrix (Fin n) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n))
    (σ2 α : ℝ) (f h : EuclideanSpace ℝ (Fin n))
    (hpos : ∀ i : Fin n, 0 < Matrix.toEuclideanLin K f i + σ2) :
    fderiv ℝ (coordinateShiftedObjective n K d σ2 α) f h =
      (∑ i : Fin n,
        ((Matrix.toEuclideanLin K f i - max (d i) 0) /
            (Matrix.toEuclideanLin K f i + σ2)) *
          Matrix.toEuclideanLin K h i) +
      α * inner ℝ f h := by
  rw [coordinateShiftedObjective_eq_fun_add_const, fderiv_add_const]
  exact fderiv_shiftedObjective_apply n K d σ2 α f h hpos

/-- At positive shifted predictions, the gradient of the coordinate-shifted objective
applies the transpose of `K` to the clipped residual ratios and adds `α • f`. -/
theorem gradient_coordinateShiftedObjective (n : ℕ)
    (K : Matrix (Fin n) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n))
    (σ2 α : ℝ) (f : EuclideanSpace ℝ (Fin n))
    (hpos : ∀ i : Fin n, 0 < Matrix.toEuclideanLin K f i + σ2) :
    gradient (coordinateShiftedObjective n K d σ2 α) f =
      Matrix.toEuclideanLin K.transpose
        (WithLp.toLp 2
          (fun i ↦
            (Matrix.toEuclideanLin K f i - max (d i) 0) /
              (Matrix.toEuclideanLin K f i + σ2))) +
        α • f := by
  rw [coordinateShiftedObjective_eq_fun_add_const, gradient_add_const]
  exact gradient_shiftedObjective n K d σ2 α f hpos

/-- At positive shifted predictions, the Hessian of the coordinate-shifted objective
acts by `Kᵀ D(f) K + α I`, with `D(f)` the shifted Poisson curvature diagonal. -/
theorem hessian_coordinateShiftedObjective_apply (n : ℕ)
    (K : Matrix (Fin n) (Fin n) ℝ) (d : EuclideanSpace ℝ (Fin n))
    (σ2 α : ℝ) (f h : EuclideanSpace ℝ (Fin n))
    (hpos : ∀ i : Fin n, 0 < Matrix.toEuclideanLin K f i + σ2) :
    hessian (coordinateShiftedObjective n K d σ2 α) f h =
      Matrix.toEuclideanLin
        (K.transpose * shiftedHessianDiagonal n K d σ2 f * K +
          α • (1 : Matrix (Fin n) (Fin n) ℝ)) h := by
  have hgrad : gradient (coordinateShiftedObjective n K d σ2 α) =
      gradient (shiftedObjective n K d σ2 α) := by
    funext x
    rw [coordinateShiftedObjective_eq_fun_add_const, gradient_add_const]
  rw [hessian_def, hgrad, ← hessian_def]
  exact hessian_shiftedObjective_apply n K d σ2 α f h hpos

end PoissonInverse
