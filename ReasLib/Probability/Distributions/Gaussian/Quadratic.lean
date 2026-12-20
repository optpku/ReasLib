/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/

module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import ReasLib.Probability.Moments.SubGaussianQuadratic

import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear and quadratic exponential moments of standard Gaussians

The standard Gaussian law has exact linear exponential moments. Spectral diagonalization
gives exponential integrability and quantitative bounds for positive quadratic forms.
-/

public section

open MeasureTheory Real
open scoped BigOperators NNReal

namespace ProbabilityTheory

/-- A linear projection along `v` of a standard Gaussian has the MGF of a
centered real Gaussian with variance `‖v‖ ^ 2`. -/
lemma mgf_innerSL_stdGaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (v : E) (t : ℝ) :
    mgf (fun x : E => inner ℝ v x) (stdGaussian E) t =
      exp (‖v‖ ^ 2 * t ^ 2 / 2) := by
  let L : StrongDual ℝ E := innerSL ℝ v
  have hmap : (stdGaussian E).map L =
      gaussianReal ((stdGaussian E)[L]) Var[L; stdGaussian E].toNNReal :=
    IsGaussian.map_eq_gaussianReal L
  have hLaw : HasLaw L (gaussianReal ((stdGaussian E)[L]) Var[L; stdGaussian E].toNNReal)
      (stdGaussian E) := ⟨L.continuous.measurable.aemeasurable, hmap⟩
  have hmgf := mgf_gaussianReal hLaw t
  have hmean : (stdGaussian E)[L] = 0 := integral_strongDual_stdGaussian L
  have hvar : (Var[L; stdGaussian E].toNNReal : ℝ) = ‖v‖ ^ 2 := by
    rw [variance_dual_stdGaussian L]
    simp [L, innerSL_apply_norm]
  change mgf (⇑L) (stdGaussian E) t = exp (‖v‖ ^ 2 * t ^ 2 / 2)
  rw [hmgf, hmean, hvar]
  ring_nf

/-- Every real exponential tilt of a fixed linear projection of a standard Gaussian is integrable. -/
lemma integrable_exp_innerSL_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (v : E) (t : ℝ) :
    Integrable (fun x : E => exp (t * inner ℝ v x)) (stdGaussian E) := by
  rw [← mgf_pos_iff]
  rw [mgf_innerSL_stdGaussian v t]
  exact exp_pos _

/-- The exponential integral of the linear projection along `v` under the
standard Gaussian law equals `exp (‖v‖ ^ 2 * t ^ 2 / 2)`. -/
lemma integral_exp_innerSL_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (v : E) (t : ℝ) :
    ∫ x : E, exp (t * inner ℝ v x) ∂(stdGaussian E) =
      exp (‖v‖ ^ 2 * t ^ 2 / 2) := by
  exact mgf_innerSL_stdGaussian v t

/-- A standard real Gaussian has a sub-Gaussian MGF certificate with unit variance proxy. -/
lemma hasSubgaussianMGF_id_gaussianReal_zero_one :
    HasSubgaussianMGF id (1 : ℝ≥0) (gaussianReal 0 1) where
  integrable_exp_mul t := by
    simpa [id_eq] using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t
  mgf_le t := by
    rw [mgf_id_gaussianReal]
    simp only [zero_mul, NNReal.coe_one, one_mul, zero_add]
    rfl

private lemma symmetric_inner_apply_eq_sum_eigenvalues_repr {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) (x : E) :
    inner ℝ (T x) x =
      ∑ i : Fin (Module.finrank ℝ E),
        hT.eigenvalues rfl i * ((hT.eigenvectorBasis rfl).repr x i) ^ 2 := by
  let b := hT.eigenvectorBasis (by rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  calc
    inner ℝ (T x) x = inner ℝ (b.repr (T x)) (b.repr x) := by
      rw [b.repr.inner_map_map]
    _ = ∑ i : Fin (Module.finrank ℝ E),
        hT.eigenvalues rfl i * ((hT.eigenvectorBasis rfl).repr x i) ^ 2 := by
      have hcoord :
          ∀ i : Fin (Module.finrank ℝ E),
            b.repr (T x) i = hT.eigenvalues rfl i * b.repr x i := by
        intro i
        simpa [b] using hT.eigenvectorBasis_apply_self_apply
          (by rfl : Module.finrank ℝ E = Module.finrank ℝ E) x i
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [hcoord i]
      rw [Real.inner_apply]
      simp [b]
      ring_nf

/-- Gaussian square-form bound for a positive symmetric operator, proved by spectral
diagonalization and one-dimensional square-exponential estimates. -/
lemma integral_exp_quadratic_stdGaussian_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (T : E →L[ℝ] E) (hTpos : T.toLinearMap.IsPositive) {θ : ℝ} (hθ : 0 ≤ θ)
    (hsmall : ∀ i : Fin (Module.finrank ℝ E),
      θ * hTpos.isSymmetric.eigenvalues rfl i * exp 1 ≤ 1 / 2) :
    ∫ x : E, exp (θ * inner ℝ (T x) x) ∂(stdGaussian E) ≤
      exp (2 * exp 1 ^ 2 * θ *
        (∑ i : Fin (Module.finrank ℝ E), hTpos.isSymmetric.eigenvalues rfl i)) := by
  let hsym := hTpos.isSymmetric
  let b := hsym.eigenvectorBasis (by rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  let lam : Fin (Module.finrank ℝ E) → ℝ := fun i => hsym.eigenvalues rfl i
  have hnonneg : ∀ i : Fin (Module.finrank ℝ E), 0 ≤ lam i := by
    intro i
    simpa [lam, hsym] using hTpos.nonneg_eigenvalues
      (by rfl : Module.finrank ℝ E = Module.finrank ℝ E) i
  have hsynth_aemeas :
      AEMeasurable (fun z : Fin (Module.finrank ℝ E) → ℝ => ∑ i, z i • b i)
        (Measure.pi fun _ : Fin (Module.finrank ℝ E) => gaussianReal 0 1) := by
    exact (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).smul continuous_const).aemeasurable
  have hf_aesm :
      AEStronglyMeasurable (fun x : E => exp (θ * inner ℝ (T x) x))
        (Measure.map (fun z : Fin (Module.finrank ℝ E) → ℝ => ∑ i, z i • b i)
          (Measure.pi fun _ : Fin (Module.finrank ℝ E) => gaussianReal 0 1)) := by
    fun_prop
  rw [stdGaussian_eq_map_pi_orthonormalBasis b]
  rw [integral_map hsynth_aemeas hf_aesm]
  have hpoint : ∀ z : Fin (Module.finrank ℝ E) → ℝ,
      exp (θ * inner ℝ (T (∑ i, z i • b i)) (∑ i, z i • b i)) =
        ∏ i : Fin (Module.finrank ℝ E), exp ((θ * lam i) * z i ^ 2) := by
    intro z
    change exp (θ * inner ℝ (T.toLinearMap (∑ i, z i • b i)) (∑ i, z i • b i)) =
      ∏ i : Fin (Module.finrank ℝ E), exp ((θ * lam i) * z i ^ 2)
    have hquad :=
      symmetric_inner_apply_eq_sum_eigenvalues_repr T.toLinearMap hsym (∑ i, z i • b i)
    rw [hquad]
    have hsum_eq :
        (∑ i : Fin (Module.finrank ℝ E),
            hsym.eigenvalues rfl i * (hsym.eigenvectorBasis rfl).repr
              (∑ i, z i • b i) i ^ 2) =
          ∑ i : Fin (Module.finrank ℝ E), lam i * z i ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      have hcoord :
          (hsym.eigenvectorBasis rfl).repr (∑ i, z i • b i) i = z i := by
        change b.repr (∑ i, z i • b i) i = z i
        simpa only [LinearIsometryEquiv.apply_symm_apply] using
          congrArg (fun x : E => b.repr x i) (b.sum_repr_symm (WithLp.toLp 2 z))
      rw [hcoord]
    rw [hsum_eq]
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  calc
    ∫ (x : Fin (Module.finrank ℝ E) → ℝ),
        exp (θ * inner ℝ (T (∑ i, x i • b i)) (∑ i, x i • b i))
        ∂Measure.pi (fun x => gaussianReal 0 1)
        = ∫ (x : Fin (Module.finrank ℝ E) → ℝ),
          ∏ i : Fin (Module.finrank ℝ E), exp ((θ * lam i) * x i ^ 2)
        ∂Measure.pi (fun x => gaussianReal 0 1) := by
          apply integral_congr_ae
          filter_upwards with z
          exact hpoint z
    _ = ∏ i : Fin (Module.finrank ℝ E),
          ∫ x : ℝ, exp ((θ * lam i) * x ^ 2) ∂gaussianReal 0 1 := by
          simpa using (integral_fintype_prod_eq_prod (𝕜 := ℝ)
            (ι := Fin (Module.finrank ℝ E)) (E := fun _ => ℝ)
            (f := fun i x => exp ((θ * lam i) * x ^ 2))
            (μ := fun _ => gaussianReal 0 1))
    _ ≤ ∏ i : Fin (Module.finrank ℝ E),
          exp (2 * exp 1 * ((θ * lam i) * 1 * exp 1)) := by
          apply Finset.prod_le_prod₀
          · intro i _
            exact integral_nonneg_of_ae (ae_of_all _ fun x => exp_nonneg _)
          · intro i _
            have hθi : 0 ≤ θ * lam i := mul_nonneg hθ (hnonneg i)
            have hle := integral_exp_mul_sq_le_exp_linear_of_hasSubgaussianMGF_of_le
              (μ := gaussianReal 0 1) hasSubgaussianMGF_id_gaussianReal_zero_one
              (θ := θ * lam i) (C0 := 1) hθi (by norm_num) (by norm_num) ?_
            · simpa [id_eq] using hle
            · simpa [mul_assoc] using hsmall i
    _ = exp (2 * exp 1 ^ 2 * θ *
          (∑ i : Fin (Module.finrank ℝ E), lam i)) := by
          rw [← Real.exp_sum]
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring

/-- Gaussian square-form integrability for a positive symmetric operator, under the
strict bound `θ * λ * exp 1 < 1` at every eigenvalue `λ`. -/
lemma integrable_exp_quadratic_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (T : E →L[ℝ] E) (hTpos : T.toLinearMap.IsPositive) {θ : ℝ} (hθ : 0 ≤ θ)
    (hsmall : ∀ i : Fin (Module.finrank ℝ E),
      θ * hTpos.isSymmetric.eigenvalues rfl i * exp 1 < 1) :
    Integrable (fun x : E => exp (θ * inner ℝ (T x) x)) (stdGaussian E) := by
  let hsym := hTpos.isSymmetric
  let b := hsym.eigenvectorBasis (by rfl : Module.finrank ℝ E = Module.finrank ℝ E)
  let lam : Fin (Module.finrank ℝ E) → ℝ := fun i => hsym.eigenvalues rfl i
  have hnonneg : ∀ i : Fin (Module.finrank ℝ E), 0 ≤ lam i := by
    intro i
    simpa [lam, hsym] using hTpos.nonneg_eigenvalues
      (by rfl : Module.finrank ℝ E = Module.finrank ℝ E) i
  have hsynth_aemeas :
      AEMeasurable (fun z : Fin (Module.finrank ℝ E) → ℝ => ∑ i, z i • b i)
        (Measure.pi fun _ : Fin (Module.finrank ℝ E) => gaussianReal 0 1) := by
    exact (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).smul continuous_const).aemeasurable
  have hf_aesm :
      AEStronglyMeasurable (fun x : E => exp (θ * inner ℝ (T x) x))
        (Measure.map (fun z : Fin (Module.finrank ℝ E) → ℝ => ∑ i, z i • b i)
          (Measure.pi fun _ : Fin (Module.finrank ℝ E) => gaussianReal 0 1)) := by
    fun_prop
  have hpoint : ∀ z : Fin (Module.finrank ℝ E) → ℝ,
      exp (θ * inner ℝ (T (∑ i, z i • b i)) (∑ i, z i • b i)) =
        ∏ i : Fin (Module.finrank ℝ E), exp ((θ * lam i) * z i ^ 2) := by
    intro z
    change exp (θ * inner ℝ (T.toLinearMap (∑ i, z i • b i)) (∑ i, z i • b i)) =
      ∏ i : Fin (Module.finrank ℝ E), exp ((θ * lam i) * z i ^ 2)
    have hquad :=
      symmetric_inner_apply_eq_sum_eigenvalues_repr T.toLinearMap hsym (∑ i, z i • b i)
    rw [hquad]
    have hsum_eq :
        (∑ i : Fin (Module.finrank ℝ E),
            hsym.eigenvalues rfl i * (hsym.eigenvectorBasis rfl).repr
              (∑ i, z i • b i) i ^ 2) =
          ∑ i : Fin (Module.finrank ℝ E), lam i * z i ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      have hcoord :
          (hsym.eigenvectorBasis rfl).repr (∑ i, z i • b i) i = z i := by
        change b.repr (∑ i, z i • b i) i = z i
        simpa only [LinearIsometryEquiv.apply_symm_apply] using
          congrArg (fun x : E => b.repr x i) (b.sum_repr_symm (WithLp.toLp 2 z))
      rw [hcoord]
    rw [hsum_eq]
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [stdGaussian_eq_map_pi_orthonormalBasis b]
  rw [integrable_map_measure hf_aesm hsynth_aemeas]
  refine (MeasureTheory.Integrable.fintype_prod (𝕜 := ℝ)
    (ι := Fin (Module.finrank ℝ E)) (E := ℝ)
    (f := fun i x => exp ((θ * lam i) * x ^ 2))
    (μ := fun _ => gaussianReal 0 1) ?_).congr ?_
  · intro i
    have hθi : 0 ≤ θ * lam i := mul_nonneg hθ (hnonneg i)
    exact integrable_exp_mul_sq_of_hasSubgaussianMGF_of_le
      (μ := gaussianReal 0 1) hasSubgaussianMGF_id_gaussianReal_zero_one
      (θ := θ * lam i) (C0 := 1) hθi (by norm_num) (by norm_num) (by
        simpa [mul_assoc] using hsmall i)
  · filter_upwards with z
    exact (hpoint z).symm

end ProbabilityTheory
