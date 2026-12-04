module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.Correction.StoppedAttempt

/-!
# Finite observables for stopped corrected LALM attempts

The measurable finite record collects all latent sample rows before the horizon,
the padded primal and multiplier paths through the terminal index, and the base
steps before the horizon. Its primal and multiplier coordinates agree with the
corresponding stopped-attempt observables.

The success record requires each positive primal coordinate through the horizon
to lie in the localization set. Its preimage under the finite observable is
exactly the terminal success event.
-/

/-!
# Finite observables of stopped LALM attempts

For a fixed horizon, the observable records the sample rows and base steps before
the terminal index and the primal and multiplier paths through that index. The
observable is measurable, and membership in the success-record set is equivalent
to success of the stopped attempt.
-/

public section

open MeasureTheory
open scoped NNReal

namespace LALM.Correction

universe u v

open StochasticRun.Localization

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
variable {X : Set (EuclideanSpace ℝ (Fin n))}
variable {Q B b : ℕ+}

/-- The finite-horizon record type for a stopped scheduled attempt. It contains all
latent samples in each of the `K` rows, primal and multiplier paths through index
`K`, and base steps at indices below `K`. -/
abbrev stoppedAttemptFiniteObservableType
    (Ξ : Type u) (n m K : ℕ) :=
  (Fin K → ℕ → Ξ) ×
    (Fin (K + 1) → EuclideanSpace ℝ (Fin n)) ×
      (Fin (K + 1) → EuclideanSpace ℝ (Fin m)) ×
        (Fin K → EuclideanSpace ℝ (Fin n))

/-- The finite-horizon observable records every latent sample in each in-horizon
row, the stopped primal and multiplier paths through the terminal index, and the
in-horizon base steps. -/
@[expose] noncomputable def stoppedAttemptFiniteObservable
    (attempt : StoppedAttempt h oracle ℙ x₀ multiplier₀ params Q B b
      confidence K X) (ω : Ω) :
    stoppedAttemptFiniteObservableType Ξ n m K :=
  (fun k i ↦ attempt.sample k.1 i ω,
    fun k ↦ StoppedAttempt.point attempt k.1 ω,
    fun k ↦ StoppedAttempt.multiplier attempt k.1 ω,
    fun k ↦ StoppedAttempt.baseStep attempt k.1 ω)

/-- A supported finite-record coordinate agrees with
the stopped primal path at the corresponding natural index. -/
theorem stoppedAttemptFiniteObservable_point
    (attempt : StoppedAttempt h oracle ℙ x₀ multiplier₀ params Q B b
      confidence K X)
    (k : ℕ) (hk : k < K + 1) (ω : Ω) :
    (stoppedAttemptFiniteObservable attempt ω).2.1
        (Fin.ofNat (K + 1) k) =
      StoppedAttempt.point attempt k ω := by
  unfold stoppedAttemptFiniteObservable
  simp only [Fin.ofNat_eq_cast, Fin.val_natCast, Nat.mod_eq_of_lt hk]

/-- A supported finite-record coordinate agrees with
the stopped multiplier path at the corresponding natural index. -/
theorem stoppedAttemptFiniteObservable_multiplier
    (attempt : StoppedAttempt h oracle ℙ x₀ multiplier₀ params Q B b
      confidence K X)
    (k : ℕ) (hk : k < K + 1) (ω : Ω) :
    (stoppedAttemptFiniteObservable attempt ω).2.2.1
        (Fin.ofNat (K + 1) k) =
      StoppedAttempt.multiplier attempt k ω := by
  unfold stoppedAttemptFiniteObservable
  simp only [Fin.ofNat_eq_cast, Fin.val_natCast, Nat.mod_eq_of_lt hk]

/-- A record succeeds when its primal coordinates at indices `1` through `K`
lie in `X`. Membership depends only on those primal coordinates. -/
def successRecord
    (K : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))) :
    Set (stoppedAttemptFiniteObservableType Ξ n m K) :=
  {z | ∀ k : Fin K, z.2.1 k.succ ∈ X}

omit [MeasurableSpace Ξ] in
/-- Membership in a finite success record means that
every positive primal coordinate through the horizon lies in `X`. -/
theorem mem_successRecord_iff
    (K : ℕ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (z : stoppedAttemptFiniteObservableType Ξ n m K) :
    z ∈ successRecord (Ξ := Ξ) (n := n) (m := m) K X ↔
      ∀ k : Fin K, z.2.1 k.succ ∈ X := by
  rfl

/-- Pulling the finite success record back through
one stopped-attempt observable gives its terminal success event. -/
theorem stoppedAttemptFiniteObservable_mem_successRecord_iff
    (attempt : StoppedAttempt h oracle ℙ x₀ multiplier₀ params Q B b
      confidence K X) (omega : Ω) :
    stoppedAttemptFiniteObservable attempt omega ∈
        successRecord (Ξ := Ξ) (n := n) (m := m) K X ↔
      omega ∈ StoppedAttempt.successEvent attempt := by
  change (∀ k : Fin K,
      StoppedAttempt.point attempt k.succ.val omega ∈ X) ↔
    omega ∈ StoppedAttempt.successEvent attempt
  constructor
  · intro hrecord
    apply (StoppedAttempt.mem_successEvent_iff_points_mem attempt omega).mpr
    intro j hjOne hjK
    let k : Fin K := ⟨j - 1, by omega⟩
    have hk : k.succ.val = j := by
      dsimp [k]
      omega
    rw [← hk]
    exact hrecord k
  · intro hsuccess k
    have hkOne : 1 ≤ k.succ.val := Nat.succ_pos k.val
    have hkK : k.succ.val ≤ K := by omega
    exact (StoppedAttempt.mem_successEvent_iff_points_mem attempt omega).mp
      hsuccess k.succ.val hkOne hkK

/-- The record-level finite success set is measurable whenever
the localization set is measurable. -/
theorem measurableSet_successRecord
    (K : ℕ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (hX : MeasurableSet X) :
    MeasurableSet (successRecord (Ξ := Ξ) (n := n) (m := m) K X) := by
  change MeasurableSet {z : stoppedAttemptFiniteObservableType Ξ n m K |
    ∀ k : Fin K, z.2.1 k.succ ∈ X}
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun k ↦
    hX.preimage ((measurable_pi_apply k.succ).comp measurable_snd.fst)

/-- The finite stopped-attempt observable is measurable in the
underlying probability space. -/
theorem measurable_stoppedAttemptFiniteObservable
    (attempt : StoppedAttempt h oracle ℙ x₀ multiplier₀ params Q B b
      confidence K X) :
    Measurable (stoppedAttemptFiniteObservable attempt) := by
  have hsample : Measurable
      (fun (ω : Ω) (k : Fin K) (i : ℕ) ↦ attempt.sample k.1 i ω) := by
    apply Measurable.of_eval
    intro k
    apply Measurable.of_eval
    intro i
    exact attempt.measurable_sample k.1 i
  have hpoint : Measurable
      (fun (ω : Ω) (k : Fin (K + 1)) ↦
        StoppedAttempt.point attempt k.1 ω) := by
    apply Measurable.of_eval
    intro k
    exact StoppedAttempt.measurable_point attempt k.1
  have hmultiplier : Measurable
      (fun (ω : Ω) (k : Fin (K + 1)) ↦
        StoppedAttempt.multiplier attempt k.1 ω) := by
    apply Measurable.of_eval
    intro k
    exact StoppedAttempt.measurable_multiplier attempt k.1
  have hbaseStep : Measurable
      (fun (ω : Ω) (k : Fin K) ↦ StoppedAttempt.baseStep attempt k.1 ω) := by
    apply Measurable.of_eval
    intro k
    exact StoppedAttempt.measurable_baseStep attempt k.1
  change Measurable (fun ω ↦
    ((fun (k : Fin K) (i : ℕ) ↦ attempt.sample k.1 i ω),
      (fun (k : Fin (K + 1)) ↦ StoppedAttempt.point attempt k.1 ω),
      (fun (k : Fin (K + 1)) ↦ StoppedAttempt.multiplier attempt k.1 ω),
      (fun (k : Fin K) ↦ StoppedAttempt.baseStep attempt k.1 ω)))
  exact hsample.prodMk (hpoint.prodMk (hmultiplier.prodMk hbaseStep))

end LALM.Correction

end
