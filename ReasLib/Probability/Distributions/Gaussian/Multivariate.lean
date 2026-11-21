module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import ReasLib.Probability.Moments.CovarianceMatrix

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

end ProbabilityTheory
