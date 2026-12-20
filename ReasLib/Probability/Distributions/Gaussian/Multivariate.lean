/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang, Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import ReasLib.LinearAlgebra.Matrix.Cholesky
public import ReasLib.Probability.Moments.CovarianceMatrix

import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Multivariate Gaussian laws

A multivariate Gaussian law is determined by its mean and positive-semidefinite
covariance matrix. Under a matrix map `A`, these parameters become `A μ` and
`A C Aᵀ`. For positive-definite covariance, a Cholesky factor gives a
construction as an affine image of a standard Gaussian vector.

For the positive-definite predicate `HasMultivariateNormalLaw`, the module gives
equivalent descriptions by the laws of all scalar projections and by the
characteristic function. The projection along `v` has mean `⟪v, μ⟫` and variance
`vᵀ C v`.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 15.
* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 4.
-/

public section

open scoped ProbabilityTheory

namespace ProbabilityTheory

universe u v

namespace HasLaw

/-- A random vector with law `multivariateGaussian μ C` under `P` has mean `μ` under `P`. -/
theorem integral_eq_of_multivariateGaussian
    {Ω : Type u} {n : Type v} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    {P : MeasureTheory.Measure Ω}
    {X : Ω → EuclideanSpace ℝ n} {μ : EuclideanSpace ℝ n} {C : Matrix n n ℝ}
    (hX : HasLaw X (multivariateGaussian μ C) P) :
    ∫ ω, X ω ∂P = μ := by
  calc
    ∫ ω, X ω ∂P = ∫ x, x ∂multivariateGaussian μ C := hX.integral_eq
    _ = μ := integral_id_multivariateGaussian

/-- A random vector with law `multivariateGaussian μ C` under `P` has centered covariance
matrix `C` under `P` when `C` is positive semidefinite. -/
theorem covarianceMatrix_eq_of_multivariateGaussian
    {Ω : Type u} {n : Type v} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    {P : MeasureTheory.Measure Ω}
    {X : Ω → EuclideanSpace ℝ n} {μ : EuclideanSpace ℝ n} {C : Matrix n n ℝ}
    (hX : HasLaw X (multivariateGaussian μ C) P) (hC : C.PosSemidef) :
    covarianceMatrix P X = C := by
  ext i j
  rw [covarianceMatrix_apply]
  have hEval (k : n) :
      AEMeasurable (fun x : EuclideanSpace ℝ n ↦ x k) (multivariateGaussian μ C) :=
    (PiLp.continuous_apply 2 (fun _ : n ↦ ℝ) k).measurable.aemeasurable
  calc
    cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] =
        cov[fun x ↦ x i, fun x ↦ x j; multivariateGaussian μ C] :=
      hX.covariance_fun_comp (hEval i) (hEval j)
    _ = C i j := covariance_eval_multivariateGaussian hC i j

open MeasureTheory

/-- If `X` has multivariate Gaussian law with mean `μ` and positive-semidefinite covariance matrix `C`,
then the linear image `A X` has multivariate Gaussian law with mean `A μ` and covariance matrix
`A C Aᵀ`. -/
theorem matrix_image_multivariateGaussian
    {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} {d m : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (μ : EuclideanSpace ℝ (Fin d)) (C : Matrix (Fin d) (Fin d) ℝ) (hC : C.PosSemidef)
    (A : Matrix (Fin m) (Fin d) ℝ) (hX : HasLaw X (multivariateGaussian μ C) P) :
    HasLaw (fun ω ↦ Matrix.toEuclideanLin A (X ω))
      (multivariateGaussian (Matrix.toEuclideanLin A μ) (A * C * A.transpose)) P := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hAC : (A * C * A.transpose).PosSemidef :=
    hC.mul_mul_conjTranspose_same A
  have hA :
      HasLaw L
        (multivariateGaussian (Matrix.toEuclideanLin A μ) (A * C * A.transpose))
        (multivariateGaussian μ C) := by
    refine ⟨by fun_prop, ?_⟩
    apply IsGaussian.ext
    · simp only [id_eq, integral_id_multivariateGaussian]
      rw [ContinuousLinearMap.integral_id_map IsGaussian.integrable_id L,
        integral_id_multivariateGaussian]
      simp [L]
    · ext x y
      have hLadj : L.adjoint = (Matrix.toEuclideanLin A.transpose).toContinuousLinearMap := by
        rw [show L = (Matrix.toEuclideanLin A).toContinuousLinearMap by rfl,
          ← LinearMap.adjoint_toContinuousLinearMap (Matrix.toEuclideanLin A)]
        simpa using congrArg LinearMap.toContinuousLinearMap
          (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A).symm
      have hx : (L.adjoint x).ofLp = A.transpose.mulVec x.ofLp := by
        rw [hLadj]
        change ((Matrix.toLpLin 2 2 A.transpose) x).ofLp = A.transpose.mulVec x.ofLp
        simp
      have hy : (L.adjoint y).ofLp = A.transpose.mulVec y.ofLp := by
        rw [hLadj]
        change ((Matrix.toLpLin 2 2 A.transpose) y).ofLp = A.transpose.mulVec y.ofLp
        simp
      calc
        covarianceBilin ((multivariateGaussian μ C).map L) x y
            = covarianceBilin (multivariateGaussian μ C) (L.adjoint x) (L.adjoint y) := by
                simpa using covarianceBilin_map IsGaussian.memLp_two_id L x y
        _ = (L.adjoint x).ofLp ⬝ᵥ (C.mulVec (L.adjoint y).ofLp) := by
              rw [covarianceBilin_multivariateGaussian hC]
        _ = A.transpose.mulVec x.ofLp ⬝ᵥ (C.mulVec (A.transpose.mulVec y.ofLp)) := by rw [hx, hy]
        _ = x.ofLp ⬝ᵥ ((A * C * A.transpose).mulVec y.ofLp) := by
              rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, Matrix.dotProduct_mulVec,
                Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, Matrix.mul_assoc]
              simp [Matrix.mul_assoc]
        _ =
            covarianceBilin
              (multivariateGaussian (Matrix.toEuclideanLin A μ) (A * C * A.transpose)) x y := by
              rw [covarianceBilin_multivariateGaussian hAC]
  apply (hA.comp hX).congr
  exact Filter.Eventually.of_forall fun ω ↦ by rfl

open scoped MatrixOrder in
/-- Adding a constant vector `μ` to a vector with law `multivariateGaussian 0 C` under `P`
gives law `multivariateGaussian μ C` under the same measure. -/
theorem const_add_multivariateGaussian_zero
    {Ω : Type u} {n : Type v} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]
    {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ n} {μ : EuclideanSpace ℝ n} {C : Matrix n n ℝ}
    (hX : HasLaw X (multivariateGaussian 0 C) P) :
    HasLaw (fun ω ↦ μ + X ω) (multivariateGaussian μ C) P := by
  refine HasLaw.comp ?_ hX
  let f : EuclideanSpace ℝ n → EuclideanSpace ℝ n :=
    fun x ↦ 0 + (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (CFC.sqrt C)) x
  refine ⟨by fun_prop, ?_⟩
  -- Unfold the centered law and compose its pushforward with translation.
  calc
    _ = (stdGaussian (EuclideanSpace ℝ n)).map (HAdd.hAdd μ ∘ f) :=
      Measure.map_map (measurable_const_add μ) (by fun_prop : Measurable f)
    _ = multivariateGaussian μ C := by
      unfold multivariateGaussian
      apply congrArg (fun g ↦ (stdGaussian (EuclideanSpace ℝ n)).map g)
      funext x
      simp only [Function.comp_apply, f, zero_add]

/-- For a positive definite real covariance matrix `C` and a vector `W` with standard Gaussian
law under `P`, there is a lower triangular factor `A` with `A * A.transpose = C` such that the
affine image `ω ↦ μ + Matrix.toEuclideanLin A (W ω)` has law `multivariateGaussian μ C` under
`P`. -/
theorem exists_lowerTriangular_gaussianFactor
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : Ω → EuclideanSpace ℝ (Fin d)} {μ : EuclideanSpace ℝ (Fin d)}
    {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.PosDef) (hW : HasLaw W (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    ∃ A : Matrix (Fin d) (Fin d) ℝ,
      A.BlockTriangular OrderDual.toDual ∧
      A * A.transpose = C ∧
      HasLaw (fun ω ↦ μ + Matrix.toEuclideanLin A (W ω))
        (multivariateGaussian μ C) P := by
  obtain ⟨A, hAtri, hACov⟩ := hC.exists_lowerTriangular_mul_transpose
  have hW' : HasLaw W (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)) P := by
    simpa only [multivariateGaussian_zero_one] using hW
  have hOne : (1 : Matrix (Fin d) (Fin d) ℝ).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self (1 : Matrix (Fin d) (Fin d) ℝ)
  have hLinear :
      HasLaw (fun ω ↦ Matrix.toEuclideanLin A (W ω)) (multivariateGaussian 0 C) P := by
    -- Use the linear image law with zero mean and identity covariance.
    simpa only [map_zero, Matrix.mul_one, hACov] using
      matrix_image_multivariateGaussian
        (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ) hOne A hW'
  exact ⟨A, hAtri, hACov, hLinear.const_add_multivariateGaussian_zero⟩

end HasLaw

/-- Two multivariate Gaussian measures with positive-semidefinite covariance matrices
are equal if and only if their means and covariance matrices agree. -/
theorem multivariateGaussian_eq_iff
    {n : Type u} [Fintype n] [DecidableEq n]
    {μ₁ μ₂ : EuclideanSpace ℝ n} {C₁ C₂ : Matrix n n ℝ}
    (hC₁ : C₁.PosSemidef) (hC₂ : C₂.PosSemidef) :
    multivariateGaussian μ₁ C₁ = multivariateGaussian μ₂ C₂ ↔
      μ₁ = μ₂ ∧ C₁ = C₂ := by
  constructor
  · intro h
    have hμ : μ₁ = μ₂ := by
      simpa only [integral_id_multivariateGaussian] using
        congrArg (fun ν ↦ ∫ x, x ∂ν) h
    have hC : C₁ = C₂ := by
      ext i j
      simpa only [covariance_eval_multivariateGaussian hC₁ i j,
        covariance_eval_multivariateGaussian hC₂ i j] using
          congrArg (fun ν ↦ cov[fun x ↦ x i, fun x ↦ x j; ν]) h
    exact ⟨hμ, hC⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A random vector `X` with values in `ℝ^ι` is multivariate normally
distributed with expectation `μ` and covariance matrix `C` if `C` is positive definite and `X`
has the canonical multivariate Gaussian law `multivariateGaussian μ C` under `P`. -/
@[expose]
def HasMultivariateNormalLaw {Ω : Type u} [MeasurableSpace Ω] {ι : Type v}
    [Fintype ι] [DecidableEq ι] (X : Ω → EuclideanSpace ℝ ι) (P : MeasureTheory.Measure Ω)
    (μ : EuclideanSpace ℝ ι) (C : Matrix ι ι ℝ) : Prop :=
  C.PosDef ∧ HasLaw X (multivariateGaussian μ C) P

/-- The canonical multivariate Gaussian measure realizes its own multivariate normal law. -/
theorem HasMultivariateNormalLaw.id {ι : Type v} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι)
    (C : Matrix ι ι ℝ) (hC : C.PosDef) :
    HasMultivariateNormalLaw (fun x : EuclideanSpace ℝ ι ↦ x) (multivariateGaussian μ C) μ C :=
  ⟨hC, HasLaw.id⟩

namespace HasMultivariateNormalLaw

variable {Ω : Type u} [MeasurableSpace Ω] {ι : Type v}
variable [Fintype ι] [DecidableEq ι]
variable {X : Ω → EuclideanSpace ℝ ι} {P : MeasureTheory.Measure Ω}
variable {μ : EuclideanSpace ℝ ι} {C : Matrix ι ι ℝ}

/-- The covariance matrix of a multivariate normal law is positive definite. -/
theorem posDef (hX : HasMultivariateNormalLaw X P μ C) : C.PosDef :=
  hX.1

/-- A vector with multivariate normal law has distribution `multivariateGaussian μ C`. -/
theorem hasLaw (hX : HasMultivariateNormalLaw X P μ C) :
    HasLaw X (multivariateGaussian μ C) P :=
  hX.2

/-- A multivariate normal random vector has expectation `μ`. -/
theorem integral_eq_mean (hX : HasMultivariateNormalLaw X P μ C) :
    P[X] = μ :=
  hX.hasLaw.integral_eq_of_multivariateGaussian

/-- The covariance between the `i`-th and `j`-th coordinates of a multivariate normal random
vector is the `(i,j)` entry of its covariance matrix. -/
theorem covariance_eval_eq (hX : HasMultivariateNormalLaw X P μ C) (i j : ι) :
    cov[fun ω ↦ X ω i, fun ω ↦ X ω j; P] = C i j := by
  simpa only [covarianceMatrix_apply] using congrArg (fun M : Matrix ι ι ℝ ↦ M i j)
    (hX.hasLaw.covarianceMatrix_eq_of_multivariateGaussian hX.posDef.posSemidef)

end HasMultivariateNormalLaw

section Projections

open MeasureTheory
open scoped RealInnerProductSpace

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {μ : EuclideanSpace ℝ ι} {C : Matrix ι ι ℝ}

/-- For positive-semidefinite `C`, the image of `multivariateGaussian μ C` under
`x ↦ ⟪v, x⟫` is a real Gaussian with mean `⟪v, μ⟫` and variance `vᵀ C v`. -/
theorem map_toDualMap_multivariateGaussian (hC : C.PosSemidef) (v : EuclideanSpace ℝ ι) :
    (multivariateGaussian μ C).map (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ ι) v) =
      gaussianReal ⟪v, μ⟫ (Real.toNNReal (dotProduct v.ofLp (C.mulVec v.ofLp))) := by
  rw [IsGaussian.map_eq_gaussianReal]
  congr 1
  · rw [ContinuousLinearMap.integral_comp_id_comm IsGaussian.integrable_id,
      integral_id_multivariateGaussian]
    rfl
  · congr 1
    calc
      Var[⇑(InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ ι) v); multivariateGaussian μ C] =
          covarianceBilin (multivariateGaussian μ C) v v := by
            change Var[fun x ↦ ⟪v, x⟫; multivariateGaussian μ C] = _
            exact (covarianceBilin_self IsGaussian.memLp_two_id v).symm
      _ = dotProduct v.ofLp (C.mulVec v.ofLp) := covarianceBilin_multivariateGaussian hC v v

variable {Ω : Type u} [MeasurableSpace Ω]
variable {X : Ω → EuclideanSpace ℝ ι} {P : Measure Ω}

/-- The expectation under `P` of the `i`-th coordinate of a multivariate normal random
vector with mean `μ` is `μ i`. -/
theorem HasMultivariateNormalLaw.integral_eval_eq
    (hX : HasMultivariateNormalLaw X P μ C) (i : ι) : ∫ ω, X ω i ∂P = μ i := by
  have hcoord : HasLaw (fun ω ↦ X ω i) (gaussianReal (μ i) (C i i).toNNReal) P :=
    (measurePreserving_eval_multivariateGaussian hX.posDef.posSemidef (i := i)).hasLaw.comp hX.hasLaw
  rw [hcoord.integral_eq, integral_id_gaussianReal]

/-- The projection `⟪v, X⟫` of a multivariate normal random vector with mean `μ` and
covariance `C` has real Gaussian law under `P` with mean `⟪v, μ⟫` and variance `vᵀ C v`. -/
theorem HasMultivariateNormalLaw.hasLaw_inner
    (hX : HasMultivariateNormalLaw X P μ C) (v : EuclideanSpace ℝ ι) :
    HasLaw (fun ω ↦ ⟪v, X ω⟫)
      (gaussianReal ⟪v, μ⟫ (Real.toNNReal (dotProduct v.ofLp (C.mulVec v.ofLp)))) P := by
  have hL :
      HasLaw (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ ι) v)
        (gaussianReal ⟪v, μ⟫ (Real.toNNReal (dotProduct v.ofLp (C.mulVec v.ofLp))))
        (multivariateGaussian μ C) :=
    ⟨by fun_prop, map_toDualMap_multivariateGaussian hX.posDef.posSemidef v⟩
  apply (hL.comp hX.hasLaw).congr
  exact Filter.Eventually.of_forall fun ω ↦
    (InnerProductSpace.toDualMap_apply_apply (𝕜 := ℝ) (x := v) (y := X ω)).symm

/-- The characteristic function of a multivariate normal random vector with mean `μ` and
covariance `C` is `t ↦ exp (i⟪t, μ⟫ - tᵀ C t / 2)`. -/
theorem HasMultivariateNormalLaw.charFun_eq
    (hX : HasMultivariateNormalLaw X P μ C) (t : EuclideanSpace ℝ ι) :
    charFun (P.map X) t =
      Complex.exp (⟪t, μ⟫ * Complex.I - dotProduct t.ofLp (C.mulVec t.ofLp) / 2) := by
  rw [hX.hasLaw.map_eq, charFun_multivariateGaussian hX.posDef.posSemidef]

omit [DecidableEq ι] in
/-- Gaussian laws for all inner products with `X` imply that `X` is
`P`-almost everywhere measurable. -/
private lemma aemeasurable_of_allInner_gaussianLaw
    (hlinear : ∀ v : EuclideanSpace ℝ ι,
      HasLaw (fun ω ↦ ⟪v, X ω⟫)
        (gaussianReal ⟪v, μ⟫ (Real.toNNReal (dotProduct v.ofLp (C.mulVec v.ofLp)))) P) :
    AEMeasurable X P := by
  have hcoord : AEMeasurable (fun ω i ↦ X ω i) P := by
    refine AEMeasurable.of_eval fun i ↦ ?_
    simpa only [EuclideanSpace.basisFun_inner] using
      (hlinear (EuclideanSpace.basisFun ι ℝ i)).aemeasurable
  exact (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable.aemeasurable.comp_aemeasurable hcoord

omit [DecidableEq ι] in
/-- The prescribed real Gaussian laws for all projections of an almost everywhere measurable
vector give the Gaussian characteristic-function formula for its pushforward. -/
private lemma charFun_eq_exp_of_allInner_gaussianLaw
    (hX_meas : AEMeasurable X P) (hC : C.PosDef)
    (hlinear : ∀ v : EuclideanSpace ℝ ι,
      HasLaw (fun ω ↦ ⟪v, X ω⟫)
        (gaussianReal ⟪v, μ⟫ (Real.toNNReal (dotProduct v.ofLp (C.mulVec v.ofLp)))) P)
    (t : EuclideanSpace ℝ ι) :
    charFun (P.map X) t =
      Complex.exp (⟪t, μ⟫ * Complex.I - dotProduct t.ofLp (C.mulVec t.ofLp) / 2) := by
  rw [charFun_eq_charFunDual_toDualMap, charFunDual_eq_charFun_map_one]
  have hmap :
      (P.map X).map (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ ι) t) =
        P.map (fun ω ↦ ⟪t, X ω⟫) := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hX_meas]
    rfl
  rw [hmap, (hlinear t).map_eq, charFun_gaussianReal]
  have hnonneg : 0 ≤ dotProduct t.ofLp (C.mulVec t.ofLp) :=
    hC.posSemidef.dotProduct_mulVec_nonneg t.ofLp
  simp [Real.toNNReal_of_nonneg hnonneg]

/-- For positive-definite `C`, the characteristic-function formula with mean `μ` and
covariance `C` determines the law of `X` under `P`. -/
theorem HasMultivariateNormalLaw.of_charFun_eq
    (hC : C.PosDef)
    (hchar : ∀ t : EuclideanSpace ℝ ι,
      charFun (P.map X) t =
        Complex.exp (⟪t, μ⟫ * Complex.I - dotProduct t.ofLp (C.mulVec t.ofLp) / 2)) :
    HasMultivariateNormalLaw X P μ C := by
  have hprob : IsProbabilityMeasure (P.map X) := by
    rw [isProbabilityMeasure_iff_real]
    simpa [charFun_zero] using hchar 0
  have hfinite : IsFiniteMeasure (P.map X) := ⟨by rw [hprob.measure_univ]; exact ENNReal.one_lt_top⟩
  have hmap : P.map X = multivariateGaussian μ C :=
    @Measure.ext_of_charFun _ _ _ _ _ _ _ _ _ hfinite inferInstance
      (funext fun t ↦ (hchar t).trans (charFun_multivariateGaussian hC.posSemidef t).symm)
  have hX_meas : AEMeasurable X P := by
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
    · letI := hι
      letI : Subsingleton (EuclideanSpace ℝ ι) :=
        ⟨fun _ _ ↦ PiLp.ext fun j ↦ isEmptyElim j⟩
      exact aemeasurable_of_subsingleton_codomain
    · by_contra hX
      have hP : P ≠ 0 := by
        intro hP
        subst P
        exact hX aemeasurable_zero_measure
      have hdiag : C i i = 0 := by
        rw [← variance_eval_multivariateGaussian hC.posSemidef i, ← hmap,
          Measure.map_of_not_aemeasurable_of_ne_zero hX hP, variance_dirac]
      exact (ne_of_gt (hC.diag_pos (i := i))) hdiag
  exact ⟨hC, ⟨hX_meas, hmap⟩⟩

/-- A random vector has multivariate normal law with mean `μ` and covariance `C` under `P`
if and only if `C` is positive definite and every projection `⟪v, X⟫` has real Gaussian law
under `P` with mean `⟪v, μ⟫` and variance `vᵀ C v`. -/
theorem hasMultivariateNormalLaw_iff_forall_hasLaw_inner :
    HasMultivariateNormalLaw X P μ C ↔
      C.PosDef ∧
        ∀ v : EuclideanSpace ℝ ι,
          HasLaw (fun ω ↦ ⟪v, X ω⟫)
            (gaussianReal ⟪v, μ⟫ (Real.toNNReal (dotProduct v.ofLp (C.mulVec v.ofLp)))) P := by
  constructor
  · intro hX
    exact ⟨hX.posDef, hX.hasLaw_inner⟩
  · rintro ⟨hC, hlinear⟩
    have hX_meas : AEMeasurable X P := aemeasurable_of_allInner_gaussianLaw hlinear
    exact .of_charFun_eq hC (charFun_eq_exp_of_allInner_gaussianLaw hX_meas hC hlinear)

/-- A random vector has multivariate normal law with mean `μ` and covariance `C` under `P`
if and only if `C` is positive definite and the characteristic function of its pushforward
is `t ↦ exp (i⟪t, μ⟫ - tᵀ C t / 2)`. -/
theorem hasMultivariateNormalLaw_iff_charFun_eq :
    HasMultivariateNormalLaw X P μ C ↔
      C.PosDef ∧
        ∀ t : EuclideanSpace ℝ ι,
          charFun (P.map X) t =
            Complex.exp (⟪t, μ⟫ * Complex.I - dotProduct t.ofLp (C.mulVec t.ofLp) / 2) :=
  ⟨fun hX ↦ ⟨hX.posDef, hX.charFun_eq⟩, fun ⟨hC, hchar⟩ ↦ .of_charFun_eq hC hchar⟩

end Projections

end ProbabilityTheory
