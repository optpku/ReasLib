/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Martingale.BorelCantelli

/-!
# Local time at zero

The local time of an integer-valued walk counts its visits to zero strictly
before time `n`. Advancing the time by one adds the indicator that the
walk is at zero at time `n`. For a walk with measurable coordinates under a
finite measure, the local time is integrable and its integral is the sum
of the earlier return probabilities.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 10.
-/

public section

open MeasureTheory
open scoped BigOperators ProbabilityTheory ENNReal

namespace ProbabilityTheory

variable {Ω : Type*}

/-- The local time of an integer-valued walk at `0`, counting visits before time `n`. -/
@[expose]
noncomputable def localTimeAtZero (X : ℕ → Ω → ℤ) : ℕ → Ω → ℝ :=
  BorelCantelli.process (fun
    | 0 => ∅
    | n + 1 => {ω | X n ω = 0})

-- Proof sketch: unfold the event-counting owner process, split the cumulative sum over
-- `Finset.range (n + 1)` into `Finset.range n` and the last index `n`, and observe that the new
-- contribution is `1` exactly on the event `X n = 0`.
/-- The local time at `0` evolves by adding the indicator of the event that the walk is at `0` at
the previous time. -/
theorem localTimeAtZero_succ (X : ℕ → Ω → ℤ) (n : ℕ) :
    localTimeAtZero X (n + 1) =
      fun ω ↦ localTimeAtZero X n ω +
        if X n ω = 0 then 1 else 0 := by
  ext ω
  unfold localTimeAtZero
  simp only [BorelCantelli.process]
  rw [Finset.sum_range_succ, Pi.add_apply]
  congr
  by_cases h : X n ω = 0 <;> simp [h]

variable [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℤ}

/-- If the walk is measurable at each time, then the return-event
indicator at time `n` is integrable. -/
private theorem integrable_zeroReturnIndicator_of_measurable
    [IsFiniteMeasure P] (hX_meas : ∀ n, Measurable (X n)) (n : ℕ) :
    Integrable (fun ω ↦ if X n ω = 0 then (1 : ℝ) else 0) P := by
  let s : Set Ω := {ω | X n ω = 0}
  have hXn : Measurable (X n) := hX_meas n
  have hs : MeasurableSet s := by
    change MeasurableSet (X n ⁻¹' ({0} : Set ℤ))
    simpa [s] using hXn (measurableSet_singleton (0 : ℤ))
  have hEq : (fun ω ↦ if X n ω = 0 then (1 : ℝ) else 0) = s.indicator (fun _ ↦ (1 : ℝ)) := by
    funext ω
    by_cases hω : X n ω = 0 <;> simp [s, hω]
  rw [hEq]
  exact (integrable_const (1 : ℝ)).indicator hs

/-- If the walk is measurable at each time, then the integral of the
return-event indicator is the corresponding return probability. -/
private theorem integral_zeroReturnIndicator_eq_prob_of_measurable
    [IsFiniteMeasure P] (hX_meas : ∀ n, Measurable (X n)) (n : ℕ) :
    ∫ ω, (if X n ω = 0 then (1 : ℝ) else 0) ∂P = P.real {ω | X n ω = 0} := by
  -- Proof comment: rewrite the indicator in set-indicator form and apply
  -- `integral_indicator_one`.
  let s : Set Ω := {ω | X n ω = 0}
  have hXn : Measurable (X n) := hX_meas n
  have hs : MeasurableSet s := by
    change MeasurableSet (X n ⁻¹' ({0} : Set ℤ))
    simpa [s] using hXn (measurableSet_singleton (0 : ℤ))
  have hEq : (fun ω ↦ if X n ω = 0 then (1 : ℝ) else 0) = s.indicator (fun _ ↦ (1 : ℝ)) := by
    funext ω
    by_cases hω : X n ω = 0 <;> simp [s, hω]
  rw [hEq]
  exact integral_indicator_one (μ := P) hs

/-- If the walk is measurable at each time, then the local-time process
is integrable at each fixed time. -/
theorem integrable_localTimeAtZero_of_measurable
    [IsFiniteMeasure P] (hX_meas : ∀ n, Measurable (X n)) (n : ℕ) :
    Integrable (fun ω ↦ localTimeAtZero X n ω) P := by
  induction n with
  | zero =>
      -- Proof comment: the local time starts from the zero function.
      simp [localTimeAtZero, BorelCantelli.process]
  | succ n ih =>
      -- Proof comment: the next local-time value is the previous one plus the return indicator.
      rw [localTimeAtZero_succ]
      exact ih.add (integrable_zeroReturnIndicator_of_measurable (P := P) (X := X) hX_meas n)

/-- If the walk is measurable at each time, then the expected local time
is the sum of the return probabilities at the earlier times. -/
theorem integral_localTimeAtZero_eq_sum_returns_of_measurable
    [IsFiniteMeasure P] (hX_meas : ∀ n, Measurable (X n)) (n : ℕ) :
    ∫ ω, localTimeAtZero X n ω ∂P =
      ∑ i ∈ Finset.range n, P.real {ω | X i ω = 0} := by
  induction n with
  | zero =>
      -- Proof comment: both the local time and the finite sum vanish at time `0`.
      simp [localTimeAtZero, BorelCantelli.process]
  | succ n ih =>
      -- Proof comment: adding one more time step adds exactly the indicator of the return event
      -- at time `n`.
      rw [localTimeAtZero_succ, integral_add
        (integrable_localTimeAtZero_of_measurable (P := P) (X := X) hX_meas n)
        (integrable_zeroReturnIndicator_of_measurable (P := P) (X := X) hX_meas n),
        ih, Finset.sum_range_succ,
        integral_zeroReturnIndicator_eq_prob_of_measurable (P := P) (X := X) hX_meas n]

end ProbabilityTheory
