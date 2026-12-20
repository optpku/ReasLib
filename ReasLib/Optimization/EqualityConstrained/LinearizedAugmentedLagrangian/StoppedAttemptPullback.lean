/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.EqualityConstrained.LinearizedAugmentedLagrangian.StoppedObservables
public import Mathlib.Probability.HasLaw
import ReasLib.Probability.Independence.MeasurePreserving

/-!
# Pullback of finite stopped attempts

A measure-preserving map transports a finite stopped attempt by precomposition
of its sample coordinates and states. The pullback preserves the oracle law,
mutual independence of samples, and independence of the pre-batch state from
the current batch. It also preserves the initial state and the stopped
transition recursion, and the complete observable pulls back along the same map.
-/

public section

open MeasureTheory

namespace LALM.FiniteStopped

universe u v w

variable {n m : ℕ}
variable {Ξ : Type u} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
variable {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {Ω' : Type w} [MeasurableSpace Ω'] {P' : Measure Ω'}
  [IsProbabilityMeasure P']
variable {f : EuclideanSpace ℝ (Fin n) → ℝ}
variable {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
variable {x₀ : EuclideanSpace ℝ (Fin n)}
variable {multiplier₀ : EuclideanSpace ℝ (Fin m)}
variable {h : EqualityConstrained.Regularity f c}
variable {oracle : EqualityConstrained.StochasticOracle f h.region ν}
variable {params : LALM.Parameters h x₀ multiplier₀}

namespace StoppedAttempt

variable {Q B b : ℕ+} {confidence : ℝ} {K : ℕ}
variable {X : Set (EuclideanSpace ℝ (Fin n))}

/-- Pull back every latent sample coordinate of a
finite stopped attempt. -/
@[expose] def pullSample
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X)
    (phi : Ω' → Ω) (k i : ℕ) (omega : Ω') : Ξ :=
  attempt.sample k i (phi omega)

/-- Pull back every state of a finite stopped
attempt. -/
@[expose] def pullState
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X)
    (phi : Ω' → Ω) (k : Fin (K + 1)) (omega : Ω') : PreBatchState n m :=
  attempt.state k (phi omega)

omit [IsProbabilityMeasure P'] in
/-- Pulled sample coordinates are measurable. -/
theorem measurable_pullSample
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X)
    (phi : Ω' → Ω) (hphi : MeasurePreserving phi P' P) (k i : ℕ) :
    Measurable (pullSample attempt phi k i) :=
  (attempt.measurable_sample k i).comp hphi.measurable

omit [IsProbabilityMeasure P'] in
/-- Pulled sample coordinates retain the oracle law. -/
theorem pullSample_hasLaw
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X)
    (phi : Ω' → Ω) (hphi : MeasurePreserving phi P' P) (k i : ℕ) :
    ProbabilityTheory.HasLaw (pullSample attempt phi k i) ν P' := by
  change ProbabilityTheory.HasLaw
    (fun omega ↦ attempt.sample k i (phi omega)) ν P'
  simpa only [Function.comp_def] using
    (attempt.hasLaw_sample k i).comp hphi.hasLaw

/-- The pulled sample array remains mutually
independent. -/
theorem pullSample_iIndepFun
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X)
    (phi : Ω' → Ω) (hphi : MeasurePreserving phi P' P) :
    ProbabilityTheory.iIndepFun
      (fun ki : ℕ × ℕ ↦ pullSample attempt phi ki.1 ki.2) P' := by
  have hMeasurable : AEMeasurable
      (fun (omega : Ω) (ki : ℕ × ℕ) ↦ attempt.sample ki.1 ki.2 omega) P := by
    apply AEMeasurable.of_eval
    intro ki
    exact (attempt.measurable_sample ki.1 ki.2).aemeasurable
  have hPull := attempt.independent_sample.comp_measurePreserving hphi hMeasurable
  change ProbabilityTheory.iIndepFun
    (fun (ki : ℕ × ℕ) (omega : Ω') ↦
      attempt.sample ki.1 ki.2 (phi omega)) P'
  exact hPull

omit [IsProbabilityMeasure P'] in
/-- Pulled finite states are measurable. -/
theorem measurable_pullState
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X)
    (phi : Ω' → Ω) (hphi : MeasurePreserving phi P' P)
    (k : Fin (K + 1)) : Measurable (pullState attempt phi k) :=
  (attempt.measurable_state k).comp hphi.measurable

/-- A pulled pre-batch state remains independent of
its fresh pulled sample row. -/
theorem pullState_indep_pullSample
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X)
    (phi : Ω' → Ω) (hphi : MeasurePreserving phi P' P) (k : Fin K) :
    ProbabilityTheory.IndepFun (pullState attempt phi k.castSucc)
      (fun omega i ↦ pullSample attempt phi k i omega) P' := by
  have hState : AEMeasurable (attempt.state k.castSucc) P :=
    (attempt.measurable_state k.castSucc).aemeasurable
  have hBatch : AEMeasurable
      (fun (omega : Ω) (i : ℕ) ↦ attempt.sample k i omega) P := by
    apply AEMeasurable.of_eval
    intro i
    exact (attempt.measurable_sample k i).aemeasurable
  have hPull := (attempt.independent_state_sample k).comp_measurePreserving hphi hState hBatch
  change ProbabilityTheory.IndepFun
    (fun omega ↦ attempt.state k.castSucc (phi omega))
    (fun omega i ↦ attempt.sample k i (phi omega)) P'
  exact hPull

omit [MeasurableSpace Ω'] in
/-- The pulled stopped state has the same initial
condition. -/
theorem pullState_zero
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X)
    (phi : Ω' → Ω) (omega : Ω') :
    pullState attempt phi ⟨0, Nat.zero_lt_succ K⟩ omega =
      initialState x₀ multiplier₀ :=
  attempt.state_zero (phi omega)

omit [MeasurableSpace Ω'] in
/-- The pulled stopped state obeys the same finite
absorbing transition. -/
theorem pullState_succ
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X)
    (phi : Ω' → Ω) (k : Fin K) (omega : Ω') :
    pullState attempt phi k.succ omega =
      transition h oracle params Q B b X k.1
        (pullState attempt phi k.castSucc omega,
          fun i ↦ pullSample attempt phi k i omega) :=
  attempt.state_succ k (phi omega)

/-- A finite stopped attempt transports along a
measure-preserving map. -/
@[expose] noncomputable def pullback
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X)
    (phi : Ω' → Ω) (hphi : MeasurePreserving phi P' P) :
    StoppedAttempt h oracle P' x₀ multiplier₀ params Q B b confidence K X :=
  { measurableSet_localization := attempt.measurableSet_localization
    initial_mem := attempt.initial_mem
    region_condition := attempt.region_condition
    sample := pullSample attempt phi
    measurable_sample := measurable_pullSample attempt phi hphi
    hasLaw_sample := pullSample_hasLaw attempt phi hphi
    independent_sample := pullSample_iIndepFun attempt phi hphi
    state := pullState attempt phi
    measurable_state := measurable_pullState attempt phi hphi
    independent_state_sample := pullState_indep_pullSample attempt phi hphi
    state_zero := pullState_zero attempt phi
    state_succ := pullState_succ attempt phi }

/-- The finite observable of a pulled attempt is the
source observable evaluated after the probability-space map. -/
@[simp] theorem finiteObservable_pullback
    (attempt : StoppedAttempt h oracle P x₀ multiplier₀ params Q B b
      confidence K X)
    (phi : Ω' → Ω) (hphi : MeasurePreserving phi P' P) (omega : Ω') :
    stoppedAttemptFiniteObservable (pullback attempt phi hphi) omega =
      stoppedAttemptFiniteObservable attempt (phi omega) := by
  rfl

end StoppedAttempt

end LALM.FiniteStopped
