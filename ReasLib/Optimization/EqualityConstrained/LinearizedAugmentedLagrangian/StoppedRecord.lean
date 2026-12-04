module

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@5bf5af722d85bd5c98368c41c4066124a15e8fd3:ReasBook/Papers/TR_LALM_theory/README.md (formalization contributor).
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Finite records of stopped attempts

A horizon-`K` record contains the `K` latent sample rows, the primal and
multiplier states through index `K`, and the base steps below `K`. Success
means that each primal state at indices `1` through `K` lies in the
localization set.

A measurable localization set makes success a measurable finite intersection.
The module also defines the measurable success and failure events on records
paired with an output index.
-/

public section

open MeasureTheory

namespace LALM.Correction

universe u

/-- The finite-horizon record type for a stopped scheduled attempt. It contains all
latent samples in each of the `K` rows, primal and multiplier paths through index
`K`, and base steps at indices below `K`. -/
abbrev stoppedAttemptFiniteObservableType
    (Ξ : Type u) (n m K : ℕ) :=
  (Fin K → ℕ → Ξ) ×
    (Fin (K + 1) → EuclideanSpace ℝ (Fin n)) ×
      (Fin (K + 1) → EuclideanSpace ℝ (Fin m)) ×
        (Fin K → EuclideanSpace ℝ (Fin n))

variable {Ξ : Type u} [MeasurableSpace Ξ] {n m : ℕ}

/-- A record succeeds when its primal coordinates at indices `1` through `K`
lie in `X`. Membership depends only on those primal coordinates. -/
@[expose] def successRecord
    (K : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))) :
    Set (stoppedAttemptFiniteObservableType Ξ n m K) :=
  {z | ∀ k : Fin K, z.2.1 k.succ ∈ X}

/-- The record-level finite success set is measurable whenever
the localization set is measurable. -/
theorem measurableSet_successRecord
    (K : ℕ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (hX : MeasurableSet X) :
    MeasurableSet (successRecord (Ξ := Ξ) (n := n) (m := m) K X) := by
  change MeasurableSet {z : stoppedAttemptFiniteObservableType Ξ n m K |
    ∀ k : Fin K, z.2.1 k.succ ∈ X}
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun k ↦
    hX.preimage ((measurable_pi_apply k.succ).comp measurable_snd.fst)

namespace StoppedSafeguardedRestart

/-- Lift the record-level success set to the selector-record
product used by the restart independence hypothesis. -/
@[expose] def successRecordWithSelector
    (K : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))) :
    Set (ℕ × stoppedAttemptFiniteObservableType Ξ n m K) :=
  Prod.snd ⁻¹' successRecord (Ξ := Ξ) (n := n) (m := m) K X

/-- The lifted finite success set is measurable. -/
theorem measurableSet_successRecordWithSelector
    (K : ℕ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (hX : MeasurableSet X) :
    MeasurableSet
      (successRecordWithSelector (Ξ := Ξ) (n := n) (m := m) K X) :=
  (measurableSet_successRecord (Ξ := Ξ) (n := n) (m := m) K X hX).preimage
    measurable_snd

/-- The lifted record failure set is the measurable complement
of the finite success set. -/
@[expose] def failureRecordWithSelector
    (K : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))) :
    Set (ℕ × stoppedAttemptFiniteObservableType Ξ n m K) :=
  (successRecordWithSelector (Ξ := Ξ) (n := n) (m := m) K X)ᶜ

/-- The lifted record failure set is measurable. -/
theorem measurableSet_failureRecordWithSelector
    (K : ℕ) (X : Set (EuclideanSpace ℝ (Fin n)))
    (hX : MeasurableSet X) :
    MeasurableSet
      (failureRecordWithSelector (Ξ := Ξ) (n := n) (m := m) K X) :=
  (measurableSet_successRecordWithSelector (Ξ := Ξ) (n := n) (m := m) K X hX).compl

end StoppedSafeguardedRestart

end LALM.Correction

end
