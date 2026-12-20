/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.MeasurableSpace.Tail
public import ReasLib.MeasureTheory.Function.ConditionalExpectation.ReverseConvergence

/-!
# Convergence of backward martingales

For a real-valued martingale indexed by the order dual of the natural numbers,
the filtration decreases in ordinary time. Reverse Lévy convergence gives
almost sure and `L¹` convergence on a finite measure space to the conditional
expectation of the time-zero value given the intersection of the filtration.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 12.
-/

public section

namespace MeasureTheory

open Filter ProbabilityTheory
open scoped ProbabilityTheory Topology
open OrderDual

universe u

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]
variable {μ : Measure Ω} [IsFiniteMeasure μ]
variable {ℱ : Filtration ℕᵒᵈ mΩ} {X : ℕᵒᵈ → Ω → ℝ}

/-- The order-dual filtration stages form an antitone family on `ℕ`. -/
private lemma orderDualStages_antitone : Antitone (fun n : ℕ ↦ ℱ (toDual n)) := by
  -- Proof comment: convert the ordinary inequality on `ℕ` into the reversed inequality in
  -- `ℕᵒᵈ`, then apply the filtration monotonicity once.
  intro m n hmn
  simpa using ℱ.mono (show (toDual n : ℕᵒᵈ) ≤ toDual m by simpa using hmn)

/-- The tail `σ`-algebra of the reversed filtration is the infimum of
its stages. -/
private lemma tailMeasurableSpace_orderDual_eq_iInfStages :
    tailMeasurableSpace (ℱ ∘ toDual) = ⨅ n : ℕ, ℱ (toDual n) := by
  exact tailMeasurableSpace_eq_iInf_of_antitone orderDualStages_antitone

omit [IsFiniteMeasure μ] in
/-- Each stage of a backward martingale is the conditional expectation
of the time-zero variable onto the corresponding backward stage. -/
private lemma backwardMartingale_aeEq_condExpAtZero (hX : Martingale X ℱ μ) (n : ℕ) :
    X (toDual n) =ᵐ[μ] μ[X 0 | ℱ (toDual n)] := by
  exact (hX.condExp_ae_eq (i := toDual n) (j := 0) (Nat.zero_le n)).symm

/-- Reverse Lévy almost-sure convergence for the decreasing family
`n ↦ ℱ (toDual n)`. -/
lemma tendsto_ae_condExp_tail_orderDual {g : Ω → ℝ} (hg : Integrable g μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ μ[g | ℱ (toDual n)] ω) atTop
      (𝓝 (μ[g | tailMeasurableSpace (ℱ ∘ OrderDual.toDual)] ω)) := by
  -- Proof comment: reduce the order-dual statement to the generic antitone-family theorem and
  -- rewrite the limit `σ`-algebra using the tail/intersection identity proved above.
  have htail : tailMeasurableSpace (ℱ ∘ OrderDual.toDual) = ⨅ n : ℕ, ℱ (toDual n) :=
    tailMeasurableSpace_orderDual_eq_iInfStages (ℱ := ℱ)
  simpa [htail] using
    tendsto_ae_condExp_iInf_of_antitone (μ := μ) (m := fun n : ℕ ↦ ℱ (toDual n))
      (hm_le := fun n ↦ ℱ.le (toDual n)) orderDualStages_antitone hg

/-- Reverse Lévy `L¹` convergence for the decreasing family
`n ↦ ℱ (toDual n)`. -/
lemma tendsto_eLpNorm_condExp_tail_orderDual {g : Ω → ℝ} (hg : Integrable g μ) :
    Tendsto
      (fun n ↦ eLpNorm (μ[g | ℱ (toDual n)] - μ[g | tailMeasurableSpace (ℱ ∘ OrderDual.toDual)]) 1 μ)
      atTop (𝓝 0) := by
  -- Proof comment: the backward `L¹` theorem is the same antitone-family statement after the
  -- order-dual tail algebra is rewritten as an infimum of stages.
  have htail : tailMeasurableSpace (ℱ ∘ OrderDual.toDual) = ⨅ n : ℕ, ℱ (toDual n) :=
    tailMeasurableSpace_orderDual_eq_iInfStages (ℱ := ℱ)
  simpa [htail] using
    tendsto_eLpNorm_condExp_iInf_of_antitone (μ := μ) (m := fun n : ℕ ↦ ℱ (toDual n))
      (hm_le := fun n ↦ ℱ.le (toDual n)) orderDualStages_antitone hg

/-- A real-valued backward martingale on a finite measure space converges almost surely
to the conditional expectation of its time-zero value onto the tail `σ`-algebra. -/
theorem backward_martingale_ae_tendsto_limit (hX : Martingale X ℱ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X (toDual n) ω) atTop
      (𝓝 (μ[X 0 | tailMeasurableSpace (ℱ ∘ OrderDual.toDual)] ω)) := by
  -- Proof comment: rewrite the backward martingale stages as conditional expectations of `X 0`
  -- and then invoke the reverse Lévy helper.
  have hcond :
      ∀ᵐ ω ∂μ, Tendsto (fun n ↦ μ[X 0 | ℱ (toDual n)] ω) atTop
        (𝓝 (μ[X 0 | tailMeasurableSpace (ℱ ∘ OrderDual.toDual)] ω)) :=
    tendsto_ae_condExp_tail_orderDual (ℱ := ℱ) (μ := μ) (g := X 0) (hX.integrable 0)
  have hstage :
      ∀ᵐ ω ∂μ, ∀ n, X (toDual n) ω = μ[X 0 | ℱ (toDual n)] ω := by
    rw [ae_all_iff]
    intro n
    exact backwardMartingale_aeEq_condExpAtZero (μ := μ) (ℱ := ℱ) (X := X) hX n
  filter_upwards [hstage, hcond] with ω hω hcondω
  have hfun : (fun n ↦ X (toDual n) ω) = fun n ↦ μ[X 0 | ℱ (toDual n)] ω := by
    funext n
    exact hω n
  simpa [hfun] using hcondω

/-- A real-valued backward martingale on a finite measure space converges in `L¹`
to the conditional expectation of its time-zero value onto the tail `σ`-algebra. -/
theorem backward_martingale_tendsto_eLpNorm_one_limit (hX : Martingale X ℱ μ) :
    Tendsto
      (fun n ↦ eLpNorm (X (toDual n) - μ[X 0 | tailMeasurableSpace (ℱ ∘ OrderDual.toDual)]) 1 μ)
      atTop (𝓝 0) := by
  -- Proof comment: move the process inside the norm onto the canonical conditional-expectation
  -- family by almost-everywhere congruence, then apply the reverse Lévy `L¹` helper.
  have hcond :
      Tendsto
        (fun n ↦ eLpNorm
          (μ[X 0 | ℱ (toDual n)] - μ[X 0 | tailMeasurableSpace (ℱ ∘ OrderDual.toDual)]) 1 μ)
        atTop (𝓝 0) :=
    tendsto_eLpNorm_condExp_tail_orderDual (ℱ := ℱ) (μ := μ) (g := X 0) (hX.integrable 0)
  have hnorm :
      (fun n ↦ eLpNorm
        (X (toDual n) - μ[X 0 | tailMeasurableSpace (ℱ ∘ OrderDual.toDual)]) 1 μ) =
        fun n ↦ eLpNorm
          (μ[X 0 | ℱ (toDual n)] - μ[X 0 | tailMeasurableSpace (ℱ ∘ OrderDual.toDual)]) 1 μ := by
    funext n
    refine eLpNorm_congr_ae ?_
    filter_upwards [backwardMartingale_aeEq_condExpAtZero (μ := μ) (ℱ := ℱ) (X := X) hX n] with
      ω hω
    simp [hω]
  simpa [hnorm] using hcond

end MeasureTheory
