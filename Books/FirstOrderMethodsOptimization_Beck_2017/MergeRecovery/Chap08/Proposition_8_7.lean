import ReasLib.Analysis.Convex.Subdifferential.InnerProduct
import FirstOrderMethodsOptimization_Beck_2017.Chap08.Proposition_8_7
import FirstOrderMethodsOptimization_Beck_2017.MergeRecovery.Chap08.Assumption_8_34
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import ReasLib.MergeRecovery.PrivateAccess

universe u v

open scoped ProbabilityTheory
open MeasureTheory

section

variable {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [MeasurableSpace E] [BorelSpace E]
variable {f : E → ℝ} {x : ℕ → Ω → E} {g : ℕ → Ω → E}

-- Proof sketch: expand `StochasticProjectedSubgradientOracle.unbiased k` and rewrite membership in
-- `innerProductSubdifferentialAt` using the Chapter 3 bridge lemmas
-- `mem_innerProductSubdifferentialAt_iff`, `mem_strongDualSubdifferential`, `mem_subdifferential`,
-- and `is_subgradient_at_coe_iff`; then use `toDualMap_apply_apply` to identify the pairing with
-- the inner product.
/- Proposition 8.7: for a real-valued objective, clause (A) of Assumption 8.34 is equivalent to
saying that, for each `k`, the conditional expectation of the stochastic subgradient given `x^k`
satisfies the pointwise subgradient inequality at `x^k` almost surely, i.e. for every `z`, one has
`f z ≥ f (x^k) + ⟪E[g^k | x^k], z - x^k⟫`. Since `f` is real-valued here, `dom(f) = E`. -/
theorem source0_stochastic_projected_subgradient_unbiased_iff_ae_subgradient_inequality (k : ℕ) :
    (∀ᵐ ω ∂μ,
      μ[g k | MeasurableSpace.comap (x k) inferInstance] ω ∈
        innerProductSubdifferentialAt f (x k ω)) ↔
      ∀ᵐ ω ∂μ,
        ∀ z : E,
          f z ≥
            f (x k ω) +
              inner ℝ
                (μ[g k | MeasurableSpace.comap (x k) inferInstance] ω)
                (z - x k ω) := by
  -- Rewrite the stochastic clause pointwise through the Chapter 3 Euclidean-subgradient bridge.
  have hpointwise :
      ∀ ω : Ω,
        μ[g k | MeasurableSpace.comap (x k) inferInstance] ω ∈
            innerProductSubdifferentialAt f (x k ω) ↔
          ∀ z : E,
            f z ≥
              f (x k ω) +
                inner ℝ
                  (μ[g k | MeasurableSpace.comap (x k) inferInstance] ω)
                  (z - x k ω) := by
    intro ω
    -- The owner predicate is exactly the real-valued subgradient inequality after identifying the
    -- Riesz pairing with the inner product.
    rw [mem_innerProductSubdifferentialAt_iff, subdifferentialAt, mem_strongDualSubdifferential,
      mem_subdifferential, is_subgradient_at_coe_iff]
    simp [InnerProductSpace.toDualMap_apply_apply]
  constructor
  · intro hmem
    -- Transport the pointwise bridge along the almost-everywhere membership event.
    filter_upwards [hmem] with ω hω
    exact (hpointwise ω).1 hω
  · intro hineq
    -- The reverse implication is the same pointwise bridge used in the opposite direction.
    filter_upwards [hineq] with ω hω
    exact (hpointwise ω).2 hω

end
