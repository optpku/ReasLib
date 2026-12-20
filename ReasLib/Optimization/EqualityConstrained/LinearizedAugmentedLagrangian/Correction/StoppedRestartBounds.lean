/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StoppedRestart
import Mathlib.Analysis.SpecificLimits.Basic
import ReasLib.MeasureTheory.Integral.Countable

/-!
# Attempt count bounds for stopped correction restarts

For independent stopped attempts on a measurable localization set, the tail of the
one-based attempt count is the event that all attempts in the corresponding prefix
fail. A uniform failure probability bound of `confidence < 1` yields the tail bound
`confidence ^ t` after `t` attempts. The resulting geometric series gives almost-sure
termination and an expected attempt count at most `1 / (1 - confidence)`.
-/

/-!
# Attempt counts for safeguarded LALM restarts

For independent stopped attempts with success probability at least `1 - ε` and
`0 < ε < 1`, the probability of needing more than `t` attempts is at most `ε ^ t`.
The geometric tail gives almost-sure termination and an expected attempt count
of at most `1 / (1 - ε)`, including the successful attempt.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace LALM.Correction

universe u v

variable {n m : ℕ}
variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {params : Parameters h x₀ multiplier₀}
variable {confidence : ℝ} {K : ℕ}
variable {X : Set (EuclideanSpace ℝ (Fin n))} {hK : 2 ≤ K}

namespace StoppedSafeguardedRestart

/-- The strict tail of the one-based stopped attempt count is the intersection of
the failure events for all attempts in the corresponding finite prefix. -/
theorem attemptCount_tail_eq_failureInter
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (t : ℕ) :
    {ω | (t : ℕ∞) < attemptCount restart ω} =
      ⋂ i ∈ Finset.range t, (successEvent restart i)ᶜ := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range,
    Set.mem_compl_iff]
  cases hfirst : firstAccepted restart ω using ENat.recTopCoe with
  | top =>
      have hall := (firstAccepted_eq_top_iff restart ω).mp hfirst
      simp only [attemptCount_eq, hfirst, top_add, ENat.natCast_lt_top, true_iff]
      intro i _hi hsuccess
      exact hall i ((completionIndicator_eq_true restart i ω).mpr hsuccess)
  | coe a =>
      have hcharacterization :=
        (firstAccepted_eq_coe_iff restart a ω).mp hfirst
      simp only [attemptCount_eq, hfirst, ← ENat.natCast_one, ← ENat.natCast_add,
        ENat.natCast_lt_natCast]
      constructor
      · intro ht i hit hsuccess
        apply hcharacterization.2 i
        · omega
        · exact (completionIndicator_eq_true restart i ω).mpr hsuccess
      · intro hall
        have hta : t ≤ a := by
          by_contra hnot
          have hat : a < t := Nat.lt_of_not_ge hnot
          have hsuccess : completionIndicator restart a ω = true :=
            hcharacterization.1
          exact hall a hat ((completionIndicator_eq_true restart a ω).mp
            hsuccess)
        omega

/-- If the confidence level lies in (0, 1) and each attempt succeeds with probability at least
one minus confidence, each stopped-attempt failure probability is at most confidence. -/
lemma failureProbability_le_confidence
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (successProbability_lower : ∀ i,
      ENNReal.ofReal (1 - confidence) ≤ ℙ (successEvent restart i))
    (i : ℕ) :
    ℙ (successEvent restart i)ᶜ ≤ ENNReal.ofReal confidence := by
  have hsuccessNull : NullMeasurableSet (successEvent restart i) ℙ :=
    (measurableSet_successEvent restart i).nullMeasurableSet
  have hsuccessLower := successProbability_lower i
  have hconfidence : ENNReal.ofReal confidence ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal confidence_lt_one.le
  calc
    ℙ (successEvent restart i)ᶜ = 1 - ℙ (successEvent restart i) :=
      prob_compl_eq_one_sub₀ hsuccessNull
    _ ≤ 1 - ENNReal.ofReal (1 - confidence) :=
      tsub_le_tsub_left hsuccessLower 1
    _ = ENNReal.ofReal confidence := by
      rw [ENNReal.ofReal_sub 1 confidence_pos.le, ENNReal.ofReal_one,
        ENNReal.sub_sub_cancel ENNReal.one_ne_top hconfidence]

/-- With a measurable localization set and independent stopped attempts that each succeed with
probability at least one minus confidence, the probability that the one-based count exceeds
a natural threshold is bounded by confidence raised to that threshold. -/
theorem attemptCount_tail_le
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (hX : MeasurableSet X)
    (successProbability_lower : ∀ i,
      ENNReal.ofReal (1 - confidence) ≤ ℙ (successEvent restart i))
    (t : ℕ) :
    ℙ {ω | (t : ℕ∞) < attemptCount restart ω} ≤
      ENNReal.ofReal confidence ^ t := by
  have hfailure (i : ℕ) :
      ℙ (successEvent restart i)ᶜ ≤ ENNReal.ofReal confidence :=
    failureProbability_le_confidence restart confidence_pos confidence_lt_one
      successProbability_lower i
  have hfactor := restart.independent_attempt.measure_inter_preimage_eq_mul
    (Finset.range t)
    (sets := fun _ ↦
      failureRecordWithSelector (Ξ := Ξ) (n := n) (m := m) K X)
    (fun _ _ ↦ measurableSet_failureRecordWithSelector K X hX)
  rw [attemptCount_tail_eq_failureInter restart t]
  calc
    ℙ (⋂ i ∈ Finset.range t, (successEvent restart i)ᶜ) =
        ∏ i ∈ Finset.range t, ℙ (successEvent restart i)ᶜ := by
      simpa only [failureRecordWithSelector_preimage] using hfactor
    _ ≤ ∏ _i ∈ Finset.range t, ENNReal.ofReal confidence :=
      Finset.prod_le_prod fun i _hi ↦ hfailure i
    _ = ENNReal.ofReal confidence ^ t := by simp

/-- With a measurable localization set, independent stopped attempts and a uniform positive
success lower bound, the first accepted index is finite almost surely. -/
theorem terminatesAE
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (hX : MeasurableSet X)
    (successProbability_lower : ∀ i,
      ENNReal.ofReal (1 - confidence) ≤ ℙ (successEvent restart i)) :
    ∀ᵐ omega ∂ℙ, firstAccepted restart omega ≠ ⊤ := by
  rw [ae_iff]
  simp only [not_ne_iff]
  refine ENNReal.eq_zero_of_le_mul_pow (ε := 1)
    (ENNReal.ofReal_lt_one.mpr confidence_lt_one) ?_
  intro t
  calc
    ℙ {omega | firstAccepted restart omega = ⊤} ≤
        ℙ {omega | (t : ℕ∞) < attemptCount restart omega} := by
      apply measure_mono
      intro omega homega
      have hcount : attemptCount restart omega = ⊤ :=
        (attemptCount_eq_top_iff restart omega).2 homega
      simp only [Set.mem_ofPred_eq, hcount, ENat.natCast_lt_top]
    _ ≤ ENNReal.ofReal confidence ^ t :=
      attemptCount_tail_le restart confidence_pos confidence_lt_one hX
        successProbability_lower t
    _ = (1 : ℝ≥0) * ENNReal.ofReal confidence ^ t := by simp

/-- With a measurable localization set and independent stopped attempts, the expected one-based
attempt count is at most the reciprocal of the guaranteed success lower bound, one minus
the confidence level. -/
theorem expectedAttemptCount_le
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (ℙ := ℙ)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (hX : MeasurableSet X)
    (successProbability_lower : ∀ i,
      ENNReal.ofReal (1 - confidence) ≤ ℙ (successEvent restart i)) :
    ∫⁻ omega, (attemptCount restart omega : ℝ≥0∞) ∂ℙ ≤
      ENNReal.ofReal (1 / (1 - confidence)) := by
  calc
    (∫⁻ omega, (attemptCount restart omega : ℝ≥0∞) ∂ℙ) ≤
        ∑' t : ℕ, ℙ {omega | (t : ℕ∞) < attemptCount restart omega} :=
      lintegral_enat_le_tsum_measure_lt restart.attemptCount
    _ ≤ ∑' t : ℕ, ENNReal.ofReal confidence ^ t :=
      ENNReal.tsum_le_tsum fun t ↦
        attemptCount_tail_le restart confidence_pos confidence_lt_one hX
          successProbability_lower t
    _ = (1 - ENNReal.ofReal confidence)⁻¹ :=
      ENNReal.tsum_geometric _
    _ = ENNReal.ofReal (1 / (1 - confidence)) := by
      rw [ENNReal.ofReal_div_of_pos (sub_pos.mpr confidence_lt_one),
        ENNReal.ofReal_one, ENNReal.ofReal_sub 1 confidence_pos.le,
        ENNReal.ofReal_one, one_div]

end StoppedSafeguardedRestart

end LALM.Correction

end
