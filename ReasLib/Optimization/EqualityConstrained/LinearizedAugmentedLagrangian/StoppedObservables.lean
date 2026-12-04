/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
-/

module

/-
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedRecord
public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedSemantics

/-!
# Finite observables of stopped LALM attempts

For a fixed horizon, the observable records the sample rows and base steps before
the terminal index and the primal and multiplier paths through that index. The
observable is measurable, and membership in the success-record set is equivalent
to success of the stopped attempt.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace LALM.FiniteStopped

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
variable {X : Set (EuclideanSpace ℝ (Fin n))}
variable {Q B b : ℕ+}

/-- The finite observable of a base stopped attempt records all in-horizon sample rows,
the primal and multiplier paths through the terminal index, and the in-horizon base steps. -/
@[expose] noncomputable def stoppedAttemptFiniteObservable
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X) (omega : Ω) :
    LALM.Correction.stoppedAttemptFiniteObservableType Ξ n m K :=
  (fun k i ↦ attempt.sample k.1 i omega,
    fun k ↦ attempt.point k omega,
    fun k ↦ attempt.multiplier k omega,
    fun k ↦ attempt.baseStep k omega)

/-- Each primal coordinate of the finite record is the stopped point at that index. -/
theorem stoppedAttemptFiniteObservable_point
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X) (k : Fin (K + 1)) (omega : Ω) :
    (stoppedAttemptFiniteObservable attempt omega).2.1 k =
      attempt.point k omega := by
  rfl

/-- Each multiplier coordinate of the finite record is the stopped multiplier at that index. -/
theorem stoppedAttemptFiniteObservable_multiplier
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X) (k : Fin (K + 1)) (omega : Ω) :
    (stoppedAttemptFiniteObservable attempt omega).2.2.1 k =
      attempt.multiplier k omega := by
  rfl

/-- A finite record succeeds exactly when the stopped attempt is active at the terminal index. -/
theorem stoppedAttemptFiniteObservable_mem_successRecord_iff
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X) (omega : Ω) :
    stoppedAttemptFiniteObservable attempt omega ∈
        LALM.Correction.successRecord (Ξ := Ξ) (n := n) (m := m) K X ↔
      omega ∈ attempt.successEvent := by
  change (∀ k : Fin K, attempt.point k.succ omega ∈ X) ↔
    omega ∈ attempt.successEvent
  exact (attempt.mem_successEvent_iff_points_mem omega).symm

/-- The complete finite observable of a stopped attempt is
measurable. -/
theorem measurable_stoppedAttemptFiniteObservable
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X) :
    Measurable (stoppedAttemptFiniteObservable attempt) := by
  have hsample : Measurable
      (fun (omega : Ω) (k : Fin K) (i : ℕ) ↦ attempt.sample k.1 i omega) := by
    apply measurable_pi_lambda
    intro k
    apply measurable_pi_lambda
    intro i
    exact attempt.measurable_sample k.1 i
  have hpoint : Measurable
      (fun (omega : Ω) (k : Fin (K + 1)) ↦ attempt.point k omega) := by
    apply measurable_pi_lambda
    intro k
    exact StoppedAttemptAnalysis.measurable_point attempt k
  have hmultiplier : Measurable
      (fun (omega : Ω) (k : Fin (K + 1)) ↦ attempt.multiplier k omega) := by
    apply measurable_pi_lambda
    intro k
    simpa only [LALM.FiniteStopped.StoppedAttempt.multiplier,
      Function.comp_def] using
      (measurable_fst.comp
        (measurable_snd.comp
          (measurable_snd.comp
            (measurable_snd.comp (attempt.measurable_state k)))))
  have hbaseStep : Measurable
      (fun (omega : Ω) (k : Fin K) ↦ attempt.baseStep k omega) := by
    apply measurable_pi_lambda
    intro k
    exact StoppedAttemptAnalysis.measurable_baseStep attempt k
  exact hsample.prodMk (hpoint.prodMk (hmultiplier.prodMk hbaseStep))

end LALM.FiniteStopped

end
