/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.PathwiseIto.Euclidean
public import ReasLib.Probability.Process.PathVariation.CovariationStieltjes

/-!
# The Euclidean pathwise Itô formula with signed Stieltjes measures

When signed measures represent the pairwise quadratic covariations of a
continuous Euclidean path, the Itô correction is one half the sum over
coordinate pairs of the signed Lebesgue–Stieltjes integrals of the
corresponding Hessian entries along the path. Under the stated
regularity hypotheses, the increment of the function along the path
is the pathwise Itô integral plus this correction.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 25.
-/

@[expose] public section

open MeasureTheory ReasLib
open scoped BigOperators

namespace ProbabilityTheory.PathwiseIto

variable {d : ℕ}

/-- If the pairwise quadratic covariation paths are represented by signed Stieltjes measures and
the Hessian-entry weights are continuous on `ℝ`, then the quadratic Itô correction agrees
with the corresponding sum of signed Lebesgue--Stieltjes integrals. -/
theorem pathwiseMultidimensionalItoCorrection_eq_sum_lebesgueStieltjesIntegral
    (F : (EuclideanSpace ℝ (Fin d)) → ℝ)
    (X : VectorPathSpace d)
    (cov : Fin d → Fin d → C(NNReal, ℝ))
    (hcov :
      ∀ i j : Fin d,
        HasQuadraticCovariationAlong
          (vectorPathComponent X i)
          (vectorPathComponent X j)
          (cov i j))
    (covariationMeasure : Fin d → Fin d → SignedMeasure ℝ)
    (hcovariationMeasure :
      ∀ i j : Fin d, ∀ T : NNReal,
        cov i j T =
          signedLebesgueStieltjesIntegralUpTo
            (fun _ ↦ (1 : ℝ))
            (covariationMeasure i j)
            T)
    (hWeight :
      ∀ i j : Fin d,
        Continuous fun s : ℝ ↦ (secondPartialDeriv F i j) (X s.toNNReal))
    :
    pathwiseMultidimensionalItoCorrection F X =
      fun T ↦
        (1 / 2 : ℝ) *
          ∑ i : Fin d, ∑ j : Fin d,
              signedLebesgueStieltjesIntegralUpTo
                (fun s ↦ (secondPartialDeriv F i j) (X s.toNNReal))
                (covariationMeasure i j)
                T := by
  ext T
  rw [pathwiseMultidimensionalItoCorrection_def]
  -- Proof comment: rewrite each pairwise canonical quadratic-covariation integral by the signed
  -- Lebesgue-Stieltjes formula and then reassemble the finite double sum coordinatewise.
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i hi
  refine Finset.sum_congr rfl ?_
  intro j hj
  simpa using
    congrArg
      (fun integral : NNReal → ℝ ↦ integral T)
      (pathwiseQuadraticCovariationIntegral_eq_lebesgueStieltjesIntegral
      (Y := vectorPathComponent X i)
      (Z := vectorPathComponent X j)
      (covYY := cov i i)
      (covZZ := cov j j)
      (covYZ := cov i j)
      (H := fun s ↦ (secondPartialDeriv F i j) (X s))
      (hYY := hcov i i)
      (hZZ := hcov j j)
      (hYZ := hcov i j)
      (covariationMeasure := covariationMeasure i j)
      (hcovariationMeasure := hcovariationMeasure i j)
      (hH := hWeight i j))

/-- If the pairwise quadratic covariation paths are represented by signed Stieltjes measures, then
the pathwise Itô formula rewrites to the corresponding sum of signed Lebesgue--Stieltjes integrals. -/
theorem pathwiseMultidimensionalItoFormula_of_covariationMeasureRepresentation
    (F : (EuclideanSpace ℝ (Fin d)) → ℝ) (hf : ContDiff ℝ 2 F)
    (X : VectorPathSpace d)
    (hX : X ∈ ContinuousQuadraticCovariationClass d)
    (cov : Fin d → Fin d → C(NNReal, ℝ))
    (hcov :
      ∀ i j : Fin d,
        HasQuadraticCovariationAlong
          (vectorPathComponent X i)
          (vectorPathComponent X j)
          (cov i j))
    (covariationMeasure : Fin d → Fin d → SignedMeasure ℝ)
    (hcovariationMeasure :
      ∀ i j : Fin d, ∀ T : NNReal,
        cov i j T =
          signedLebesgueStieltjesIntegralUpTo
            (fun _ ↦ (1 : ℝ))
            (covariationMeasure i j)
            T)
    (hWeight :
      ∀ i j : Fin d,
        Continuous fun s : ℝ ↦ (secondPartialDeriv F i j) (X s.toNNReal))
    (T : NNReal) :
    F (X T) - F (X 0) =
      pathwiseMultidimensionalItoIntegral F X T +
        (1 / 2 : ℝ) *
          ∑ i : Fin d, ∑ j : Fin d,
              signedLebesgueStieltjesIntegralUpTo
                (fun s ↦ (secondPartialDeriv F i j) (X s.toNNReal))
                (covariationMeasure i j)
                T := by
  have hcorr :
      pathwiseMultidimensionalItoCorrection F X T =
        (1 / 2 : ℝ) *
          ∑ i : Fin d, ∑ j : Fin d,
              signedLebesgueStieltjesIntegralUpTo
                (fun s ↦ (secondPartialDeriv F i j) (X s.toNNReal))
                (covariationMeasure i j)
                T := by
    simpa using
      congrArg
        (fun correction : NNReal → ℝ ↦ correction T)
        (pathwiseMultidimensionalItoCorrection_eq_sum_lebesgueStieltjesIntegral
          F X cov hcov covariationMeasure hcovariationMeasure hWeight)
  rw [← hcorr]
  exact pathwiseMultidimensionalItoFormula_eq_canonicalCorrection F hf X hX T

end ProbabilityTheory.PathwiseIto
