/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

import ReasLib.Analysis.SpecialFunctions.KernelMoment
import ReasLib.Analysis.InverseProblems.Tikhonov.PowerLaw
import ReasLib.Analysis.InverseProblems.Tikhonov.PredictiveRisk.Optimality
import ReasLib.Analysis.InverseProblems.ExpectedGCV.Spectral
import ReasLib.Analysis.InverseProblems.Tikhonov.GCV.MeshProfile
import ReasLib.Analysis.InverseProblems.Tikhonov.GCV.Scaled
import ReasLib.Analysis.InverseProblems.Tikhonov.MatchedSource.Optimality
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-!
# Asymptotic optimality for matched-source Tikhonov regularization

Expected generalized cross-validation and expected prediction error select the
same positive parameter in the finite matched-source model with nonconstant
squared spectrum.

Source: optpku/ReasBook@af770e90ea20dc31b794cb6da9b2ccec9c34d929,
`ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/Chap07/Theorem_7_29.lean`.
-/

/-!
## Scope correction for the source-facing theorem

The former proof attempted three uniform derivative-sign estimates on all
positive normalized parameters.  They do not follow from the finite spectral
model above: the discrete filter uses `(n+1) * α`, whereas the former benchmark
used the continuous `β_pred` scale without the corresponding spectral/noise
normalization.  In particular its balanced `p=q=2`, `b=c=σ=1`, `t=2` sign claim
is false.  The three unproved estimates and their dependent general-asymptotic
chain are replaced here by an exact theorem under an explicit matched-source
model.  This is a restricted, realizable version of Theorem 7.29, not a proof
of the original unrestricted power-decay assertion.

For a fixed `κ > 0`, assume every squared solution coefficient in the right
singular basis equals `σ²/κ`.  The finite expected GCV criterion is then a
positive multiple of `MatchedSource.gcvScore`; the actual expected prediction
error is a positive multiple of `MatchedSource.predictiveScore`.  Weighted
Cauchy–Schwarz and an exact nonnegative risk-gap identity prove that both
criteria are minimized at `α = κ/(n+1)`.  GCV uniqueness requires two distinct
squared singular values.  No asymptotic remainder or minimizer-convergence
hypothesis is assumed.

For example, the source restriction is realized by `U=V=1` and solution
coefficients `σ / sqrt κ`; any diagonal forward matrix with two distinct
positive squared singular values gives a nonconstant admissible spectrum.
-/

open scoped Matrix

universe u

/- vogel | Chap07.Theorem_7_29 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_29
Theorem 7.29 in the finite matched-source model.
-/
#check (_root_.TikhonovGcv.matchedSource_isAsymptoticallyOptimal :
  ∀ {Ω : Type u} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (K U V : ∀ n : ℕ, Matrix (Fin n.succ) (Fin n.succ) ℝ)
    (s : ∀ n : ℕ, Fin n.succ → ℝ)
    (R : ∀ n : ℕ, ℝ → Matrix (Fin n.succ) (Fin n.succ) ℝ)
    (fTrue : ∀ n : ℕ, EuclideanSpace ℝ (Fin n.succ))
    (η : ∀ n : ℕ, Ω → EuclideanSpace ℝ (Fin n.succ)) (σ : ℝ)
    {κ : ℝ} (hκ : 0 < κ) (hσ : 0 < σ)
    (h_white : ∀ n, FilterRegularization.HasSemidiscreteWhiteNoiseModel μ (η n) σ)
    (h_svd : ∀ n, K n = U n * Matrix.diagonal (s n) * (V n)ᵀ)
    (h_tikhonov : ∀ n α, HasReconstructionSpectralRep (R n α) (U n) (V n)
      (SpectralFilter.discreteTikhonov n.succ α) (s n))
    (h_match : ∀ n (i : Fin n.succ),
      (((V n)ᵀ).toEuclideanLin (fTrue n) i) ^ 2 = σ ^ 2 / κ)
    (h_distinct : ∀ n, 1 ≤ n → ∃ i j, s n i ^ 2 ≠ s n j ^ 2)
    {alphaV alphaPred : ℕ → ℝ}
    (h_alphaV_pos : ∀ n, 0 < alphaV n)
    (h_alphaV : ParameterChoice.IsOptimalParameterFamily
      (TikhonovGcv.expectedObjective μ K R fTrue η) (fun _ ↦ Set.Ioi 0) alphaV)
    (h_alphaPred_pos : ∀ n, 0 < alphaPred n)
    (h_alphaPred : ParameterChoice.IsOptimalParameterFamily
      (TikhonovGcv.predictiveObjective μ K R fTrue η) (fun _ ↦ Set.Ioi 0) alphaPred),
    ParameterChoice.IsAsymptoticallyOptimal alphaV alphaPred)

/- Constant input scaling gives the derivative formula on the predictive benchmark
scale. Here `β` can be the benchmark at any sample size. -/
#check (show ∀ (f : ℝ → ℝ) (β t : ℝ),
    deriv (fun u ↦ f (u * β)) t = β * deriv f (t * β) from
  fun f β t ↦ by
    simpa only [smul_eq_mul, mul_comm] using deriv_comp_mul_left β f t)
