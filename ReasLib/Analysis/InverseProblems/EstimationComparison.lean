/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import ReasLib.Analysis.InverseProblems.TSVD.Asymptotics
public import ReasLib.Analysis.InverseProblems.Tikhonov.EstimationRates
import Mathlib.Tactic.Linarith

/-!
# Comparison of TSVD and Tikhonov estimation parameter rates

The TSVD filter parameter keeps the same rate in both strict regimes of the
Tikhonov power-risk model. The saturated Tikhonov rate is faster and the
spectral decay assumptions imply the normal-operator source condition.
-/

public section

open Filter
open scoped Asymptotics Topology

namespace TikhonovEstimation

universe u v w

/-- With positive scales and decay exponents greater than one, the TSVD filter
parameter has exponent `p / (p + q)`. An eventually positive Tikhonov minimizer
of the expected squared error in the exact power-risk model has the same
exponent in the strict nonsaturated regime. In the strict saturated regime
it has exponent `p / (3 * p + 1)` and is little-o of the TSVD parameter.
For infinite singular systems with exact singular-value and Fourier-coefficient
decay, a true vector orthogonal to each kernel then belongs to each normal
operator's range. -/
theorem compareOptimalParameterRates
    {Ω : Type u} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {H : Type v} {F : Type w}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (K : ℕ → H →L[ℝ] F) (fTrue : H) (b c p q σ : ℝ)
    (η : ℕ → Ω → F) (Rtikh : ℕ → ℝ → F →L[ℝ] H) (alphaE : ℕ → ℝ)
    (h_model : PowerRisk.HasPowerRiskModel
      (expectedObjective μ K Rtikh fTrue η) (nullspaceErrorFloor K fTrue) b c p q σ)
    (h_alphaE : ParameterChoice.IsOptimalParameterFamily
      (expectedObjective μ K Rtikh fTrue η) admissibleParameters alphaE)
    (h_alphaE_pos : ∀ᶠ n in atTop, 0 < alphaE n)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q) (h_σ : 0 < σ) :
    ParameterChoice.IsOrderOptimalWith (TsvdEstimation.parameterConstant b c p q)
      (TsvdEstimation.optimalFilterParameter b c p q σ)
      (fun n ↦ ((σ ^ 2) / (n : ℝ)) ^ (p / (p + q))) ∧
    (-1 < 2 * p - q →
      ParameterChoice.IsOrderOptimalWith (parameterConstantC1 b c p q) alphaE
        (fun n ↦ ((σ ^ 2) / (n : ℝ)) ^ (p / (p + q)))) ∧
    (2 * p - q < -1 →
      ParameterChoice.IsOrderOptimalWith
        (parameterConstantC2 c p (scalarSourceNormSq b c p q)) alphaE
        (fun n ↦ ((σ ^ 2) / (n : ℝ)) ^ (p / (3 * p + 1))) ∧
      alphaE =o[atTop] TsvdEstimation.optimalFilterParameter b c p q σ ∧
      ∀ (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
        (h_length : ∀ n, (S n).length = ⊤),
        (∀ n, (S n).HasAlgebraicSingularValueSquareDecay (h_length n) c p) →
        (∀ n, (S n).HasAlgebraicFourierCoefficientSquareDecay (h_length n) fTrue b q) →
        (∀ n, fTrue ∈ (K n).kerᗮ) →
        ∀ n, fTrue ∈ ((K n).adjoint.comp (K n)).range) := by
  have h_tsvd := TsvdEstimation.optimalFilterParameter_isOrderOptimalWith
    b c p q σ h_b h_c h_p h_q h_σ
  refine ⟨h_tsvd, ?_, ?_⟩
  · exact optimalParameter_nonsaturated_isOrderOptimalWith μ K fTrue b c p q σ η Rtikh alphaE
      h_model h_alphaE h_alphaE_pos h_b h_c h_p h_q h_σ
  · intro h_saturated
    have h_tikh := optimalParameter_saturated_isOrderOptimalWith μ K fTrue b c p q σ η Rtikh alphaE
      h_model h_alphaE h_alphaE_pos h_b h_c h_p h_q h_σ h_saturated
    refine ⟨h_tikh, ?_, ?_⟩
    · let δ := p / (3 * p + 1) - p / (p + q)
      have hδ : 0 < δ := by
        apply sub_pos.mpr
        exact div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith)
      have h_power : (fun n ↦ PowerRisk.noiseLevel σ n ^ (p / (3 * p + 1))) =o[atTop]
          (fun n ↦ PowerRisk.noiseLevel σ n ^ (p / (p + q))) := by
        have h_denom : ∀ᶠ n in atTop,
            PowerRisk.noiseLevel σ n ^ (p / (p + q)) = 0 →
              PowerRisk.noiseLevel σ n ^ (p / (3 * p + 1)) = 0 :=
          (PowerRisk.noiseLevel_eventuallyPos h_σ).mono fun _ hn hz ↦
            ((Real.rpow_pos_of_pos hn _).ne' hz).elim
        apply (Asymptotics.isLittleO_iff_tendsto' h_denom).2
        have h_limit : Tendsto (fun n ↦ PowerRisk.noiseLevel σ n ^ δ) atTop (𝓝 0) := by
          simpa only [Function.comp_def, Real.zero_rpow hδ.ne'] using
            (Real.continuousAt_rpow_const 0 δ (Or.inr hδ.le)).tendsto.comp
              (PowerRisk.noiseLevel_tendsto σ)
        refine h_limit.congr' ?_
        exact (PowerRisk.noiseLevel_eventuallyPos h_σ).mono fun _ hn ↦
          Real.rpow_sub hn _ _
      obtain ⟨h_tsvd_pos, h_tsvd_equiv⟩ := (ParameterChoice.IsOrderOptimalWith_iff _ _ _).1 h_tsvd
      have h_tikh_equiv := ((ParameterChoice.IsOrderOptimalWith_iff _ _ _).1 h_tikh).2
      have h_scaled := (h_power.const_mul_left
        (parameterConstantC2 c p (scalarSourceNormSq b c p q))).const_mul_right h_tsvd_pos.ne'
      exact (h_tikh_equiv.trans_isLittleO h_scaled).trans_isEquivalent h_tsvd_equiv.symm
    · intro S h_length h_singular h_fourier h_mem_kerOrth n
      exact (S n).mem_adjointComp_range_of_sourceSeries_summable (h_length n) fTrue
        (h_mem_kerOrth n) (adjointCompSourceSeries_summable_of_saturation
          (S n) (h_length n) fTrue (h_singular n) (h_fourier n) h_saturated)

end TikhonovEstimation
