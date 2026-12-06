/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Probability.PoissonLikelihood

/-!
# Negative log-likelihood and maximum likelihood for Poisson counts

At strictly positive rates, the finite Poisson negative log-likelihood splits into a
variable objective and a log-factorial constant. When every observed count is positive,
the objective is strictly convex on the positive orthant. The observed count vector
maximizes the likelihood on the full nonnegative rate space, including boundary rates.
-/

open scoped NNReal

universe u

/- vogel | Chap04.Example_4_17 | ComputationalMethodsInverseProblems_Vogel_2002.Chap04.Example_4_17
At strictly positive rates, the negative logarithm of the singleton-mass likelihood
equals the Poisson objective evaluated at the real-coerced rates plus the sum of
the log-factorials of the observed counts.
-/
#check (@_root_.PoissonLikelihood.negLog_likelihood_eq.{u} :
  ∀ {ι : Type u} [Fintype ι] (d : ι → ℕ) (rate : ι → ℝ≥0),
    (∀ i, 0 < (rate i : ℝ)) →
      -Real.log
          (ProbabilityTheory.likelihood
            (fun rate x ↦ (ProbabilityTheory.poissonVector rate).real {x})
            (fun i ↦ (d i : ℝ))
            rate) =
        PoissonLikelihood.poissonNegLogLikelihood d (fun i ↦ (rate i : ℝ)) +
          PoissonLikelihood.poissonNegLogLikelihoodConst d)

/- Every observed count must be positive for strict convexity on the positive orthant.
A zero count contributes a linear term in its coordinate. -/
#check (@_root_.PoissonLikelihood.strictConvexOn_negLogLikelihood.{u} :
  ∀ {ι : Type u} [Fintype ι] (d : ι → ℕ),
    (∀ i, 0 < d i) →
      StrictConvexOn ℝ (PoissonLikelihood.positiveOrthant ι)
        (PoissonLikelihood.poissonNegLogLikelihood d))

/- The observed count vector maximizes the singleton-mass likelihood over all
nonnegative rate vectors. The factorwise comparison applies at zero rates as well. -/
#check (@_root_.PoissonLikelihood.isMLE_observedCountVector.{u} :
  ∀ {ι : Type u} [Fintype ι] (d : ι → ℕ),
    ProbabilityTheory.IsMLE
      (ProbabilityTheory.likelihood
        (fun rate x ↦ (ProbabilityTheory.poissonVector rate).real {x})
        (fun i ↦ (d i : ℝ)))
      (fun i ↦ (d i : ℝ≥0)))

/- For a positive real weight `a`, the scalar objective attains its minimum on
the positive ray at `b = a`. -/
#check (@_root_.PoissonLikelihood.coordinateObjective_le_of_pos :
  ∀ {a b : ℝ}, 0 < a → 0 < b → a - a * Real.log a ≤ b - a * Real.log b)
