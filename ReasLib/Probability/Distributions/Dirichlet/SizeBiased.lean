/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Distributions.StickBreaking
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
public import ReasLib.MeasureTheory.Measure.Measurability

/-!
# Finite size-biased Dirichlet stick breaking

The stick-breaking construction associated with the symmetric Dirichlet law on
`n + 1` coordinates of shape `θ / (n + 1)` starts with a product of `n` beta
measures. At index `i` the shapes are `1 + θ / (n + 1)` and
`θ * (n - i) / (n + 1)`. Pushing the product through padded finite stick
breaking gives a law on real sequences. For `θ > 0`, both the input and output
are probability measures.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 24.
-/

public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace ProbabilityTheory

/-- The finite Beta product measure appearing in the size-biased stick-breaking representation of
the symmetric Dirichlet law with parameter `θ / (n + 1)` on `n + 1` coordinates. -/
@[expose] def finiteSizeBiasedDirichletInputMeasure (θ : ℝ) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i : Fin n ↦
    betaMeasure (1 + θ / (n + 1 : ℝ)) (θ * ((n - i.1 : ℝ) / (n + 1 : ℝ)))

-- Proof sketch: unfold `finiteSizeBiasedDirichletInputMeasure`; it is exactly the product of the
-- Beta laws with parameters `1 + θ/(n+1)` and `θ (n-i)/(n+1)`.
/-- The finite size-biased Dirichlet input law is the product of the Beta measures from the
stick-breaking representation of `Dir_{θ/(n+1);\,n+1}`. -/
theorem finiteSizeBiasedDirichletInputMeasure_def (θ : ℝ) (n : ℕ) :
    finiteSizeBiasedDirichletInputMeasure θ n =
      Measure.pi fun i : Fin n ↦
        betaMeasure (1 + θ / (n + 1 : ℝ)) (θ * ((n - i.1 : ℝ) / (n + 1 : ℝ))) := by
  -- The finite input law is defined as this product measure.
  rfl

/-- The law on `ℕ → ℝ` obtained by applying the finite size-biased Dirichlet stick-breaking map to
its Beta input measure. -/
def finiteSizeBiasedDirichletLaw (θ : ℝ) (n : ℕ) : Measure (ℕ → ℝ) :=
  Measure.map (paddedFiniteStickBreaking n) (finiteSizeBiasedDirichletInputMeasure θ n)

-- Proof sketch: unfold `finiteSizeBiasedDirichletLaw`; by definition it is the pushforward of the
-- finite Beta input law under `paddedFiniteStickBreaking`.
/-- The finite size-biased Dirichlet law is the pushforward of the corresponding finite Beta input
measure under the finite stick-breaking map. -/
theorem finiteSizeBiasedDirichletLaw_def (θ : ℝ) (n : ℕ) :
    finiteSizeBiasedDirichletLaw θ n =
      Measure.map (paddedFiniteStickBreaking n)
        (finiteSizeBiasedDirichletInputMeasure θ n) := by
  -- This law is defined as the pushforward of the finite input measure.
  rfl

-- Proof sketch: each factor in the product measure is a Beta probability measure when `θ > 0`,
-- and products of probability measures are probability measures.
/-- The finite Beta input measure for the size-biased Dirichlet stick-breaking construction is a
probability measure when `θ > 0`. -/
theorem isProbabilityMeasure_finiteSizeBiasedDirichletInputMeasure
    (θ : ℝ) (hθ : 0 < θ) (n : ℕ) :
    IsProbabilityMeasure (finiteSizeBiasedDirichletInputMeasure θ n) := by
  classical
  -- Each coordinate Beta law is a probability measure for positive parameters.
  have hprob :
      ∀ i : Fin n,
        IsProbabilityMeasure
          (betaMeasure (1 + θ / (n + 1 : ℝ)) (θ * ((n - i.1 : ℝ) / (n + 1 : ℝ)))) := fun i ↦ by
    have hi : 0 < (n - i.1 : ℝ) := by
      have hi' : (i.1 : ℝ) < n := by
        exact_mod_cast i.2
      linarith
    have hleft : 0 < 1 + θ / (n + 1 : ℝ) := by
      positivity
    have hright : 0 < θ * ((n - i.1 : ℝ) / (n + 1 : ℝ)) := by
      positivity
    exact isProbabilityMeasureBeta hleft hright
  -- The finite product of probability measures is again a probability measure.
  rw [finiteSizeBiasedDirichletInputMeasure_def]
  let factors : Fin n → ProbabilityMeasure ℝ := fun i ↦ ⟨_, hprob i⟩
  exact (inferInstance : IsProbabilityMeasure (Measure.pi fun i ↦ (factors i : Measure ℝ)))

-- Proof sketch: `finiteSizeBiasedDirichletLaw θ n` is a pushforward of the finite Beta input
-- probability measure, and pushforwards preserve total mass.
/-- The finite size-biased Dirichlet stick-breaking law is a probability measure when `θ > 0`. -/
theorem isProbabilityMeasure_finiteSizeBiasedDirichletLaw
    (θ : ℝ) (hθ : 0 < θ) (n : ℕ) :
    IsProbabilityMeasure (finiteSizeBiasedDirichletLaw θ n) := by
  rw [finiteSizeBiasedDirichletLaw_def]
  let inputs : ProbabilityMeasure (Fin n → ℝ) :=
    ⟨finiteSizeBiasedDirichletInputMeasure θ n,
      isProbabilityMeasure_finiteSizeBiasedDirichletInputMeasure θ hθ n⟩
  exact Measure.isProbabilityMeasure_map (μ := (inputs : Measure (Fin n → ℝ)))
    (measurable_paddedFiniteStickBreaking n).aemeasurable

/-- For `θ > 0`, the finite size-biased Dirichlet stick-breaking law bundled as a probability
measure. -/
def finiteSizeBiasedDirichletProbabilityMeasure
    (θ : ℝ) (hθ : 0 < θ) (n : ℕ) : ProbabilityMeasure (ℕ → ℝ) :=
  ⟨finiteSizeBiasedDirichletLaw θ n, isProbabilityMeasure_finiteSizeBiasedDirichletLaw θ hθ n⟩

-- Proof sketch: unfold `finiteSizeBiasedDirichletProbabilityMeasure`; it is the
-- probability-measure packaging of `finiteSizeBiasedDirichletLaw θ n`.
/-- The underlying measure of `finiteSizeBiasedDirichletProbabilityMeasure θ hθ n` is the finite
size-biased Dirichlet stick-breaking law. -/
theorem finiteSizeBiasedDirichletProbabilityMeasure_toMeasure
    (θ : ℝ) (hθ : 0 < θ) (n : ℕ) :
    (finiteSizeBiasedDirichletProbabilityMeasure θ hθ n : Measure (ℕ → ℝ)) =
      finiteSizeBiasedDirichletLaw θ n := by
  -- This coercion also forgets only the probability-measure proof.
  rfl

end ProbabilityTheory
