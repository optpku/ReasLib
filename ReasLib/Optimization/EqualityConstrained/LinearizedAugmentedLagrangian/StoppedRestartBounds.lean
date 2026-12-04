/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedRestart
import Mathlib.Analysis.SpecificLimits.Basic
import ReasLib.MeasureTheory.Integral.Countable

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

namespace LALM.FiniteStopped.StoppedSafeguardedRestart

universe u v

variable {n m : ℕ}
variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {params : LALM.Parameters h x₀ multiplier₀}
variable {confidence : ℝ} {K : ℕ}
variable {X : Set (EuclideanSpace ℝ (Fin n))} {hK : 2 ≤ K}

/-- The one-based stopped attempt count exceeds a natural threshold exactly on the
intersection of the failure events for that finite prefix of attempts. -/
theorem attemptCount_tail_eq_failureInter
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (P := P)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (t : ℕ) :
    {omega | (t : ℕ∞) < attemptCount restart omega} =
      ⋂ i ∈ Finset.range t, (successEvent restart i)ᶜ := by
  ext omega
  simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_range,
    Set.mem_compl_iff]
  cases hfirst : firstAccepted restart omega using ENat.recTopCoe with
  | top =>
      have hall := (firstAccepted_eq_top_iff restart omega).mp hfirst
      simp only [attemptCount, hfirst, top_add, ENat.coe_lt_top, true_iff]
      intro i _hi hsuccess
      exact hall i ((completionIndicator_eq_true restart i omega).mpr hsuccess)
  | coe accepted =>
      have hcharacterization :=
        (firstAccepted_eq_coe_iff restart accepted omega).mp hfirst
      simp only [attemptCount, hfirst, ← ENat.coe_one, ← ENat.coe_add,
        ENat.coe_lt_coe]
      constructor
      · intro ht i hit hsuccess
        apply hcharacterization.2 i
        · omega
        · exact (completionIndicator_eq_true restart i omega).mpr hsuccess
      · intro hall
        have hta : t ≤ accepted := by
          by_contra hnot
          have hat : accepted < t := Nat.lt_of_not_ge hnot
          exact hall accepted hat
            ((completionIndicator_eq_true restart accepted omega).mp
              hcharacterization.1)
        omega

/-- If confidence lies in (0, 1) and every stopped attempt succeeds with probability at
least one minus confidence, each failure probability is at most confidence. -/
lemma failureProbability_le_confidence
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (P := P)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (successProbability_lower : ∀ i,
      ENNReal.ofReal (1 - confidence) ≤ P (successEvent restart i))
    (i : ℕ) :
    P (successEvent restart i)ᶜ ≤ ENNReal.ofReal confidence := by
  have hsuccessNull : NullMeasurableSet (successEvent restart i) P :=
    (measurableSet_successEvent restart i).nullMeasurableSet
  have hsuccessLower := successProbability_lower i
  have hconfidence : ENNReal.ofReal confidence ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal confidence_lt_one.le
  calc
    P (successEvent restart i)ᶜ = 1 - P (successEvent restart i) :=
      prob_compl_eq_one_sub₀ hsuccessNull
    _ ≤ 1 - ENNReal.ofReal (1 - confidence) :=
      tsub_le_tsub_left hsuccessLower 1
    _ = ENNReal.ofReal confidence := by
      rw [ENNReal.ofReal_sub 1 confidence_pos.le, ENNReal.ofReal_one,
        ENNReal.sub_sub_cancel ENNReal.one_ne_top hconfidence]

/-- For independent stopped attempts with success probabilities at least one minus
confidence, where confidence lies in (0, 1), the probability that the one-based
attempt count exceeds a natural threshold is at most confidence to that power. -/
theorem attemptCount_tail_le
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (P := P)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (successProbability_lower : ∀ i,
      ENNReal.ofReal (1 - confidence) ≤ P (successEvent restart i))
    (t : ℕ) :
    P {omega | (t : ℕ∞) < attemptCount restart omega} ≤
      ENNReal.ofReal confidence ^ t := by
  have hfailure (i : ℕ) :
      P (successEvent restart i)ᶜ ≤ ENNReal.ofReal confidence :=
    failureProbability_le_confidence restart confidence_pos confidence_lt_one
      successProbability_lower i
  have hX : MeasurableSet X :=
    (restart.attempt 0).measurableSet_localization
  have hfactor := restart.independent_attempt.measure_inter_preimage_eq_mul
    (Finset.range t)
    (sets := fun _ ↦
      LALM.Correction.StoppedSafeguardedRestart.failureRecordWithSelector
        (Ξ := Ξ) (n := n) (m := m) K X)
    (fun _ _ ↦
      LALM.Correction.StoppedSafeguardedRestart.measurableSet_failureRecordWithSelector K X hX)
  rw [attemptCount_tail_eq_failureInter restart t]
  calc
    P (⋂ i ∈ Finset.range t, (successEvent restart i)ᶜ) =
        ∏ i ∈ Finset.range t, P (successEvent restart i)ᶜ := by
      simpa only [failureRecordWithSelector_preimage] using hfactor
    _ ≤ ∏ _i ∈ Finset.range t, ENNReal.ofReal confidence :=
      Finset.prod_le_prod' fun i _hi ↦ hfailure i
    _ = ENNReal.ofReal confidence ^ t := by simp

/-- For independent stopped attempts with success probabilities at least one minus
confidence, where confidence lies in (0, 1), the first accepted index is finite
almost surely. -/
theorem terminatesAE
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (P := P)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (successProbability_lower : ∀ i,
      ENNReal.ofReal (1 - confidence) ≤ P (successEvent restart i)) :
    ∀ᵐ omega ∂P, firstAccepted restart omega ≠ ⊤ := by
  rw [ae_iff]
  simp only [not_ne_iff]
  refine ENNReal.eq_zero_of_le_mul_pow (ε := 1)
    (ENNReal.ofReal_lt_one.mpr confidence_lt_one) ?_
  intro t
  calc
    P {omega | firstAccepted restart omega = ⊤} ≤
        P {omega | (t : ℕ∞) < attemptCount restart omega} := by
      apply measure_mono
      intro omega homega
      have hcount : attemptCount restart omega = ⊤ :=
        (attemptCount_eq_top_iff restart omega).2 homega
      simp only [Set.mem_setOf_eq, hcount, ENat.coe_lt_top]
    _ ≤ ENNReal.ofReal confidence ^ t :=
      attemptCount_tail_le restart confidence_pos confidence_lt_one
        successProbability_lower t
    _ = (1 : ℝ≥0) * ENNReal.ofReal confidence ^ t := by simp

/-- For independent stopped attempts with success probabilities at least one minus
confidence, where confidence lies in (0, 1), the expected one-based attempt count
is at most the reciprocal of one minus confidence. -/
theorem expectedAttemptCount_le
    (restart : StoppedSafeguardedRestart (h := h) (oracle := oracle) (P := P)
      (x₀ := x₀) (multiplier₀ := multiplier₀) (params := params)
      (confidence := confidence) (K := K) (hK := hK) (X := X))
    (confidence_pos : 0 < confidence) (confidence_lt_one : confidence < 1)
    (successProbability_lower : ∀ i,
      ENNReal.ofReal (1 - confidence) ≤ P (successEvent restart i)) :
    ∫⁻ omega, (attemptCount restart omega : ℝ≥0∞) ∂P ≤
      ENNReal.ofReal (1 / (1 - confidence)) := by
  calc
    (∫⁻ omega, (attemptCount restart omega : ℝ≥0∞) ∂P) ≤
        ∑' t : ℕ, P {omega | (t : ℕ∞) < attemptCount restart omega} :=
      MeasureTheory.lintegral_enat_le_tsum_measure_lt restart.attemptCount
    _ ≤ ∑' t : ℕ, ENNReal.ofReal confidence ^ t :=
      ENNReal.tsum_le_tsum fun t ↦
        attemptCount_tail_le restart confidence_pos confidence_lt_one
          successProbability_lower t
    _ = (1 - ENNReal.ofReal confidence)⁻¹ := ENNReal.tsum_geometric _
    _ = ENNReal.ofReal (1 / (1 - confidence)) := by
      rw [ENNReal.ofReal_div_of_pos (sub_pos.mpr confidence_lt_one),
        ENNReal.ofReal_one, ENNReal.ofReal_sub 1 confidence_pos.le,
        ENNReal.ofReal_one, one_div]

end LALM.FiniteStopped.StoppedSafeguardedRestart

end
