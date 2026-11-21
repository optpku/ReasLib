module

public import ReasLib.Analysis.Convex.EuclideanSubdifferential
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

@[expose] public section

universe u v

open scoped ProbabilityTheory
open MeasureTheory

section

variable {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [MeasurableSpace E] [BorelSpace E]
variable {f : E → ℝ} {x : ℕ → Ω → E} {g : ℕ → Ω → E}

/-- A stochastic projected subgradient oracle supplies integrable sampled directions whose
conditional expectations are subgradients along an iterate sequence, together with a positive
uniform second-moment bound. -/
structure StochasticProjectedSubgradientOracle
    (μ : Measure Ω) (f : E → ℝ) (x : ℕ → Ω → E) (g : ℕ → Ω → E) where
  integrable_subgradient (k : ℕ) : Integrable (g k) μ
  integrable_sqnorm_subgradient (k : ℕ) :
    Integrable (fun ω ↦ ‖g k ω‖ ^ (2 : ℕ)) μ
  unbiased (k : ℕ) :
    ∀ᵐ ω ∂μ,
      μ[g k | MeasurableSpace.comap (x k) inferInstance] ω ∈
        euclideanSubdifferentialAt f (x k ω)
  L_tilde_f : ℝ
  L_tilde_f_pos : 0 < L_tilde_f
  sqnorm_condexp_le (k : ℕ) :
    ∀ᵐ ω ∂μ,
      μ[(fun ω ↦ ‖g k ω‖ ^ (2 : ℕ)) | MeasurableSpace.comap (x k) inferInstance] ω ≤
        L_tilde_f ^ (2 : ℕ)

namespace StochasticProjectedSubgradientOracle

/-- The positive uniform second-moment bound carried by a stochastic projected subgradient oracle. -/
def bound {μ : Measure Ω} {f : E → ℝ} {x : ℕ → Ω → E} {g : ℕ → Ω → E}
    (h : StochasticProjectedSubgradientOracle μ f x g) : ℝ :=
  h.L_tilde_f

end StochasticProjectedSubgradientOracle


/-- For a real-valued objective, conditional-expectation membership in the Euclidean
subdifferential is equivalent almost everywhere to the corresponding affine
subgradient inequality at the iterate. -/
theorem stochastic_projected_subgradient_unbiased_iff_ae_subgradient_inequality (k : ℕ) :
    (∀ᵐ ω ∂μ,
      μ[g k | MeasurableSpace.comap (x k) inferInstance] ω ∈
        euclideanSubdifferentialAt f (x k ω)) ↔
      ∀ᵐ ω ∂μ,
        ∀ z : E,
          f z ≥
            f (x k ω) +
              inner ℝ
                (μ[g k | MeasurableSpace.comap (x k) inferInstance] ω)
                (z - x k ω) := by
  have hpointwise :
      ∀ ω : Ω,
        μ[g k | MeasurableSpace.comap (x k) inferInstance] ω ∈
            euclideanSubdifferentialAt f (x k ω) ↔
          ∀ z : E,
            f z ≥
              f (x k ω) +
                inner ℝ
                  (μ[g k | MeasurableSpace.comap (x k) inferInstance] ω)
                  (z - x k ω) := by
    intro ω
    rw [mem_euclideanSubdifferentialAt_iff, subdifferentialAt, mem_strongDualSubdifferential,
      mem_subdifferential, is_subgradient_at_coe_iff]
    simp [InnerProductSpace.toDualMap_apply_apply]
  constructor
  · intro hmem
    filter_upwards [hmem] with ω hω
    exact (hpointwise ω).1 hω
  · intro hineq
    filter_upwards [hineq] with ω hω
    exact (hpointwise ω).2 hω

end
