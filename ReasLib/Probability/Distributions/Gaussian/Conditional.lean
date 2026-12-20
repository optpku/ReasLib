/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.HasCondDistrib
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A Gaussian summand conditioned on the sum

For two independent real Gaussian variables, the conditional law of the first
given their sum is Gaussian almost everywhere with respect to the law of the
sum. Its mean is affine in the observed sum, with slope equal to the first
variance divided by the total variance. Its variance is the product of the
two variances divided by the total variance. The proof subtracts a linear
function of the sum to obtain an independent Gaussian residual.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 8.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The translated regression residual mean equals the conditional mean in centered form. -/
private lemma sumResidualMean_rewrite (μ1 μ2 α x : ℝ) :
    (μ1 - α * (μ1 + μ2)) + α * x = μ1 + α * (x - μ1 - μ2) := by
  ring

/-- Coercing the Gaussian variance parameter `⟨σ², _⟩ : ℝ≥0` back to
`ℝ` recovers the square `σ²`. -/
private lemma gaussianSquareVariance_coe (σ : ℝ) :
    (NNReal.mk (σ ^ 2) (sq_nonneg σ) : ℝ) = σ ^ 2 := by
  rfl

/-- The residual and sum of two independent Gaussian variables are jointly Gaussian by
linear transport. -/
private lemma sumResidualPairHasGaussianLaw
    (P : Measure Ω) {Z1 Z2 : Ω → ℝ} (μ1 μ2 σ1 σ2 : ℝ)
    (hZ1 : HasLaw Z1 (gaussianReal μ1 (NNReal.mk (σ1 ^ 2) (sq_nonneg σ1))) P)
    (hZ2 : HasLaw Z2 (gaussianReal μ2 (NNReal.mk (σ2 ^ 2) (sq_nonneg σ2))) P)
    (hindep : IndepFun Z1 Z2 P) :
    let α : ℝ := σ1 ^ 2 / (σ1 ^ 2 + σ2 ^ 2)
    let X : Ω → ℝ := Z1 + Z2
    let U : Ω → ℝ := fun ω ↦ Z1 ω - α * X ω
    HasGaussianLaw (fun ω ↦ (U ω, X ω)) P := by
  let α : ℝ := σ1 ^ 2 / (σ1 ^ 2 + σ2 ^ 2)
  let X : Ω → ℝ := Z1 + Z2
  let U : Ω → ℝ := fun ω ↦ Z1 ω - α * X ω
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ) -
        α • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)).prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hpair : HasGaussianLaw (fun ω ↦ (Z1 ω, Z2 ω)) P := by
    -- Proof comment: independent Gaussian coordinates are jointly Gaussian.
    exact hindep.hasGaussianLaw hZ1.hasGaussianLaw hZ2.hasGaussianLaw
  have hL :
      (L ∘ fun ω ↦ (Z1 ω, Z2 ω)) =ᵐ[P] fun ω ↦ (U ω, X ω) := by
    -- Proof comment: `L` is chosen so that its coordinates are exactly the residual and the sum.
    filter_upwards [] with ω
    simp [L, U, X, α, sub_eq_add_neg, mul_add, add_comm]
  exact (hpair.map L).congr hL

/-- The regression residual `U := Z₁ - α (Z₁ + Z₂)` is uncorrelated with
the sum `X := Z₁ + Z₂`. -/
private lemma sumResidualCovariance_eq_zero
    (P : Measure Ω) {Z1 Z2 : Ω → ℝ} (μ1 μ2 σ1 σ2 : ℝ)
    (hZ1 : HasLaw Z1 (gaussianReal μ1 (NNReal.mk (σ1 ^ 2) (sq_nonneg σ1))) P)
    (hZ2 : HasLaw Z2 (gaussianReal μ2 (NNReal.mk (σ2 ^ 2) (sq_nonneg σ2))) P)
    (hindep : IndepFun Z1 Z2 P) :
    let α : ℝ := σ1 ^ 2 / (σ1 ^ 2 + σ2 ^ 2)
    let X : Ω → ℝ := Z1 + Z2
    let U : Ω → ℝ := fun ω ↦ Z1 ω - α * X ω
    cov[U, X; P] = 0 := by
  have : IsProbabilityMeasure P := hZ1.isProbabilityMeasure
  let α : ℝ := σ1 ^ 2 / (σ1 ^ 2 + σ2 ^ 2)
  let X : Ω → ℝ := Z1 + Z2
  let U : Ω → ℝ := fun ω ↦ Z1 ω - α * X ω
  suffices hmain : cov[U, X; P] = 0 by
    simpa [α, X, U] using hmain
  have hZ1_mem : MemLp Z1 2 P := hZ1.hasGaussianLaw.memLp_two
  have hZ2_mem : MemLp Z2 2 P := hZ2.hasGaussianLaw.memLp_two
  have hX_mem : MemLp X 2 P := by
    simpa [X] using hZ1_mem.add hZ2_mem
  have hαX_mem : MemLp (fun ω ↦ α * X ω) 2 P := by
    simpa [Pi.smul_apply] using hX_mem.const_mul α
  have hcov12 : cov[Z1, Z2; P] = 0 := hindep.covariance_eq_zero hZ1_mem hZ2_mem
  have hcovZ1X : cov[Z1, X; P] = σ1 ^ 2 := by
    -- Proof comment: expand against `X = Z₁ + Z₂` and remove the mixed covariance by independence.
    dsimp [X]
    rw [covariance_add_right hZ1_mem hZ1_mem hZ2_mem, hcov12, add_zero,
      covariance_self hZ1_mem.aemeasurable, hZ1.variance_eq, variance_id_gaussianReal]
    exact gaussianSquareVariance_coe σ1
  have hvarX : Var[X; P] = σ1 ^ 2 + σ2 ^ 2 := by
    -- Proof comment: the sum variance is the sum of the diagonal variances
    -- because the cross term vanishes.
    dsimp [X]
    rw [variance_add hZ1_mem hZ2_mem, hcov12, hZ1.variance_eq,
      hZ2.variance_eq, variance_id_gaussianReal, variance_id_gaussianReal]
    simp only [mul_zero, add_zero]
    exact congrArg₂ (· + ·) (gaussianSquareVariance_coe σ1) (gaussianSquareVariance_coe σ2)
  by_cases hsum : σ1 ^ 2 + σ2 ^ 2 = 0
  · have hσ1 : σ1 = 0 := by
      nlinarith [sq_nonneg σ1, sq_nonneg σ2]
    have hσ2 : σ2 = 0 := by
      nlinarith [sq_nonneg σ1, sq_nonneg σ2]
    have hU_eq : U = Z1 := by
      funext ω
      simp [U, X, α, hσ1, hσ2]
    -- Proof comment: in the degenerate branch both Gaussian variances vanish,
    -- so the covariance is zero.
    rw [hU_eq]
    simpa [hσ1] using hcovZ1X
  · -- Proof comment: rewrite `cov[U, X]` as `cov[Z₁, X] - α Var[X]` and simplify the scalar factor.
    dsimp [U]
    rw [covariance_fun_sub_left hZ1_mem hαX_mem hX_mem,
      covariance_const_mul_left, covariance_self hX_mem.aemeasurable, hcovZ1X, hvarX]
    dsimp [α]
    field_simp [hsum]
    ring

/-- The Gaussian regression residual of `Z₁` against `Z₁ + Z₂` is independent of the sum. -/
private lemma sumResidual_indepFun
    (P : Measure Ω) {Z1 Z2 : Ω → ℝ} (μ1 μ2 σ1 σ2 : ℝ)
    (hZ1 : HasLaw Z1 (gaussianReal μ1 (NNReal.mk (σ1 ^ 2) (sq_nonneg σ1))) P)
    (hZ2 : HasLaw Z2 (gaussianReal μ2 (NNReal.mk (σ2 ^ 2) (sq_nonneg σ2))) P)
    (hindep : IndepFun Z1 Z2 P) :
    let α : ℝ := σ1 ^ 2 / (σ1 ^ 2 + σ2 ^ 2)
    let X : Ω → ℝ := Z1 + Z2
    let U : Ω → ℝ := fun ω ↦ Z1 ω - α * X ω
    IndepFun U X P := by
  -- Joint Gaussianity and zero covariance give independence.
  exact
    (sumResidualPairHasGaussianLaw P μ1 μ2 σ1 σ2 hZ1 hZ2 hindep).indepFun_of_covariance_eq_zero
      (sumResidualCovariance_eq_zero P μ1 μ2 σ1 σ2 hZ1 hZ2 hindep)

/-- For independent Gaussian variables, the residual of `Z₁` against `Z₁ + Z₂` is Gaussian with
mean `μ₁ - α (μ₁ + μ₂)` and variance `σ₁² σ₂² / (σ₁² + σ₂²)`, where
`α = σ₁² / (σ₁² + σ₂²)`. -/
private lemma sumResidualLaw_eq_gaussian
    (P : Measure Ω) {Z1 Z2 : Ω → ℝ} (μ1 μ2 σ1 σ2 : ℝ)
    (hZ1 : HasLaw Z1 (gaussianReal μ1 (NNReal.mk (σ1 ^ 2) (sq_nonneg σ1))) P)
    (hZ2 : HasLaw Z2 (gaussianReal μ2 (NNReal.mk (σ2 ^ 2) (sq_nonneg σ2))) P)
    (hindep : IndepFun Z1 Z2 P) :
    let α : ℝ := σ1 ^ 2 / (σ1 ^ 2 + σ2 ^ 2)
    let U : Ω → ℝ := fun ω ↦ Z1 ω - α * (Z1 ω + Z2 ω)
    P.map U =
      gaussianReal
        (μ1 - α * (μ1 + μ2))
        (NNReal.mk ((σ1 ^ 2 * σ2 ^ 2) / (σ1 ^ 2 + σ2 ^ 2)) (by positivity)) := by
  let α : ℝ := σ1 ^ 2 / (σ1 ^ 2 + σ2 ^ 2)
  let U : Ω → ℝ := fun ω ↦ Z1 ω - α * (Z1 ω + Z2 ω)
  by_cases hsum : σ1 ^ 2 + σ2 ^ 2 = 0
  · have hσ1 : σ1 = 0 := by
      nlinarith [sq_nonneg σ1, sq_nonneg σ2]
    have hσ2 : σ2 = 0 := by
      nlinarith [sq_nonneg σ1, sq_nonneg σ2]
    -- Proof comment: when both variances vanish, `Z₁` is already the deterministic residual.
    simpa [U, α, hsum, hσ1, hσ2] using hZ1.map_eq
  · let c1 : ℝ := σ2 ^ 2 / (σ1 ^ 2 + σ2 ^ 2)
    let c2 : ℝ := -(σ1 ^ 2 / (σ1 ^ 2 + σ2 ^ 2))
    have hU_repr : U = fun ω ↦ c1 * Z1 ω + c2 * Z2 ω := by
      funext ω
      dsimp [U, α, c1, c2]
      field_simp [hsum]
      ring
    have hscaled1 :
        HasLaw (fun ω ↦ c1 * Z1 ω)
          (gaussianReal (c1 * μ1)
            (NNReal.mk (c1 ^ 2) (sq_nonneg c1) * NNReal.mk (σ1 ^ 2) (sq_nonneg σ1))) P :=
      gaussianReal_const_mul hZ1 c1
    have hscaled2 :
        HasLaw (fun ω ↦ c2 * Z2 ω)
          (gaussianReal (c2 * μ2)
            (NNReal.mk (c2 ^ 2) (sq_nonneg c2) * NNReal.mk (σ2 ^ 2) (sq_nonneg σ2))) P :=
      gaussianReal_const_mul hZ2 c2
    have hscaled_indep :
        IndepFun (fun ω ↦ c1 * Z1 ω) (fun ω ↦ c2 * Z2 ω) P := by
      -- Scaling each coordinate is a measurable postcomposition.
      exact hindep.comp
        (show Measurable (fun x : ℝ ↦ c1 * x) by fun_prop)
        (show Measurable (fun x : ℝ ↦ c2 * x) by fun_prop)
    have hsum_map :
        P.map (fun ω ↦ c1 * Z1 ω + c2 * Z2 ω) =
          gaussianReal
            (c1 * μ1 + c2 * μ2)
            (NNReal.mk (c1 ^ 2) (sq_nonneg c1) * NNReal.mk (σ1 ^ 2) (sq_nonneg σ1) +
              NNReal.mk (c2 ^ 2) (sq_nonneg c2) * NNReal.mk (σ2 ^ 2) (sq_nonneg σ2)) := by
      simpa only [Pi.add_def] using
        gaussianReal_add_gaussianReal_of_indepFun hscaled_indep hscaled1 hscaled2
    have hmean :
        c1 * μ1 + c2 * μ2 = μ1 - α * (μ1 + μ2) := by
      dsimp [α, c1, c2]
      field_simp [hsum]
      ring
    have hvar_real :
        (c1 ^ 2) * (σ1 ^ 2) + (c2 ^ 2) * (σ2 ^ 2) = (σ1 ^ 2 * σ2 ^ 2) / (σ1 ^ 2 + σ2 ^ 2) := by
      dsimp [c1, c2]
      field_simp [hsum]
      ring
    -- Proof comment: rewrite the residual as a sum of two independent scaled Gaussians.
    calc
      P.map U = P.map (fun ω ↦ c1 * Z1 ω + c2 * Z2 ω) := by rw [hU_repr]
      _ = gaussianReal
            (c1 * μ1 + c2 * μ2)
            (NNReal.mk (c1 ^ 2) (sq_nonneg c1) * NNReal.mk (σ1 ^ 2) (sq_nonneg σ1) +
              NNReal.mk (c2 ^ 2) (sq_nonneg c2) * NNReal.mk (σ2 ^ 2) (sq_nonneg σ2)) := by
          simpa using hsum_map
      _ = gaussianReal
            (μ1 - α * (μ1 + μ2))
            (NNReal.mk ((σ1 ^ 2 * σ2 ^ 2) / (σ1 ^ 2 + σ2 ^ 2)) (by positivity)) := by
          apply gaussianReal_ext_iff.2
          constructor
          · exact hmean
          · apply NNReal.eq
            exact hvar_real

/-- If `Z₁` and `Z₂` are independent Gaussian random variables with
laws `N(μ₁, σ₁²)` and `N(μ₂, σ₂²)`, then the regular conditional distribution kernel of `Z₁` given
`Z₁ + Z₂` is, for `P.map (Z₁ + Z₂)`-almost every `x`, the Gaussian law
`N(μ₁ + (σ₁² / (σ₁² + σ₂²)) (x - μ₁ - μ₂), (σ₁²σ₂²)/(σ₁² + σ₂²))`. -/
theorem condDistrib_gaussian_left_given_sum_ae_eq
    (P : Measure Ω) {Z1 Z2 : Ω → ℝ} (μ1 μ2 σ1 σ2 : ℝ)
    (hZ1 : HasLaw Z1 (gaussianReal μ1 (NNReal.mk (σ1 ^ 2) (sq_nonneg σ1))) P)
    (hZ2 : HasLaw Z2 (gaussianReal μ2 (NNReal.mk (σ2 ^ 2) (sq_nonneg σ2))) P)
    (hindep : IndepFun Z1 Z2 P) :
    have : IsProbabilityMeasure P := hZ1.isProbabilityMeasure
    condDistrib Z1 (Z1 + Z2) P =ᵐ[P.map (Z1 + Z2)]
      fun x ↦
        gaussianReal
          (μ1 + (σ1 ^ 2 / (σ1 ^ 2 + σ2 ^ 2)) * (x - μ1 - μ2))
          (NNReal.mk ((σ1 ^ 2 * σ2 ^ 2) / (σ1 ^ 2 + σ2 ^ 2)) (by positivity)) := by
  have : IsProbabilityMeasure P := hZ1.isProbabilityMeasure
  let α : ℝ := σ1 ^ 2 / (σ1 ^ 2 + σ2 ^ 2)
  let X : Ω → ℝ := Z1 + Z2
  let U : Ω → ℝ := fun ω ↦ Z1 ω - α * X ω
  have hX : AEMeasurable X P := by
    -- Proof comment: the conditioning variable is the measurable sum `Z₁ + Z₂`.
    simpa [X] using hZ1.aemeasurable.add hZ2.aemeasurable
  have hU : AEMeasurable U P := by
    -- Proof comment: the residual is an affine combination of measurable random variables.
    change AEMeasurable (Z1 - fun ω ↦ α * X ω) P
    exact hZ1.aemeasurable.sub (hX.const_mul α)
  have hZ1_repr : (fun ω ↦ α * X ω + U ω) = Z1 := by
    -- Proof comment: this is the regression decomposition `Z₁ = α X + U`.
    funext ω
    dsimp [U, X]
    ring
  have hcond :
      condDistrib Z1 X P =ᵐ[P.map X]
        fun x ↦ (P.map U).map (fun u ↦ α * x + u) := by
    simpa [hZ1_repr] using
      condDistrib_affine_of_indepFun P hU hX α
        (sumResidual_indepFun P μ1 μ2 σ1 σ2 hZ1 hZ2 hindep)
  have hU_map :
      P.map U = gaussianReal (μ1 - α * (μ1 + μ2))
        (NNReal.mk ((σ1 ^ 2 * σ2 ^ 2) / (σ1 ^ 2 + σ2 ^ 2)) (by positivity)) :=
    sumResidualLaw_eq_gaussian P μ1 μ2 σ1 σ2 hZ1 hZ2 hindep
  -- Translate the residual Gaussian and rewrite the mean in centered form.
  filter_upwards [hcond] with x hx
  rw [hx, hU_map, gaussianReal_map_const_add, sumResidualMean_rewrite μ1 μ2 α x]

end ProbabilityTheory
