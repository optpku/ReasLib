/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.HittingTime

/-!
# A measurability counterexample at a first entrance time

The process `delayedJump` starts at zero, then takes the value ten on positive
samples and zero elsewhere. Its first entrance into the nonnegative half-line
is time zero, so the natural filtration gives a trivial stopping-time
σ-algebra. The event of ever exceeding five is the positive half-line in the
sample space, and hence is not measurable at that stopping time.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 9.
-/

public section

namespace MeasureTheory.HittingTimeCounterexample

/-- A real-valued process starting at zero and taking the value `10` at every
successor time on positive samples, with value zero on all other samples.
It hits level zero immediately and can only exceed five at a later time. -/
@[expose] noncomputable def delayedJump : ℕ → ℝ → ℝ
  | 0, _ => 0
  | _ + 1, x => if x ≤ 0 then 0 else 10

/-- The initial coordinate of `delayedJump` is the constant zero function. -/
theorem delayedJump_zero : delayedJump 0 = fun _ : ℝ ↦ (0 : ℝ) := rfl

/-- Every time slice of `delayedJump` is strongly measurable. The initial slice
is constant and every later slice is determined by the Borel half-line `(0, ∞)`. -/
theorem stronglyMeasurable_delayedJump : ∀ n, StronglyMeasurable (delayedJump n) := by
  intro n
  cases n with
  | zero =>
      rw [delayedJump_zero]
      exact stronglyMeasurable_const
  | succ n =>
      rw [stronglyMeasurable_iff_measurable]
      change Measurable (fun x : ℝ ↦ if x ≤ 0 then (0 : ℝ) else 10)
      exact Measurable.ite (measurableSet_le measurable_id measurable_const)
        measurable_const measurable_const

/-- The natural filtration of `delayedJump` is trivial at time zero because its
only observed coordinate is constant. -/
theorem natural_delayedJump_zero :
    (Filtration.natural delayedJump stronglyMeasurable_delayedJump) 0 = ⊥ := by
  change (⨆ j ≤ (0 : ℕ), MeasurableSpace.comap (delayedJump j) Real.measurableSpace) = ⊥
  refine le_antisymm (iSup₂_le fun j hj ↦ ?_) bot_le
  rw [Nat.eq_zero_of_le_zero hj, delayedJump_zero, MeasurableSpace.comap_const]

/-- The first entrance time of `delayedJump` into `[0, ∞)` is a stopping time
for its natural filtration. -/
theorem isStoppingTime_leastGE_zero :
    IsStoppingTime (Filtration.natural delayedJump stronglyMeasurable_delayedJump)
      (leastGE delayedJump 0) :=
  (Filtration.stronglyAdapted_natural stronglyMeasurable_delayedJump).adapted.isStoppingTime_leastGE 0

/-- The first entrance time of `delayedJump` into `[0, ∞)` is identically zero,
since the initial coordinate is zero on every sample. -/
theorem leastGE_zero_eq_const : leastGE delayedJump 0 = fun _ ↦ (0 : WithTop ℕ) := by
  funext x
  apply le_antisymm
  · change hittingAfter delayedJump (Set.Ici (0 : ℝ)) 0 x ≤ ((0 : ℕ) : WithTop ℕ)
    exact hittingAfter_le_of_mem (i := 0) le_rfl (by simp [delayedJump_zero])
  · change ((0 : ℕ) : WithTop ℕ) ≤ hittingAfter delayedJump (Set.Ici (0 : ℝ)) 0 x
    exact le_hittingAfter x

/-- The event that `delayedJump` ever strictly exceeds five is exactly the
positive half-line. -/
theorem exists_five_lt_delayedJump_iff (x : ℝ) :
    (∃ n, (5 : ℝ) < delayedJump n x) ↔ 0 < x := by
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => norm_num [delayedJump_zero] at hn
    | succ n =>
        by_cases hx : x ≤ 0
        · norm_num [delayedJump, hx] at hn
        · exact lt_of_not_ge hx
  · intro hx
    exact ⟨1, by norm_num [delayedJump, not_le.mpr hx]⟩

/-- The event that `delayedJump` ever exceeds five is not measurable at its first
entrance into `[0, ∞)` for the natural filtration. The stopping-time σ-algebra is
trivial, but the crossing event is the nonempty proper half-line `(0, ∞)`. -/
theorem not_measurableSet_exists_five_lt_at_leastGE_zero :
    ¬ MeasurableSet[isStoppingTime_leastGE_zero.measurableSpace]
      {x | ∃ n, (5 : ℝ) < delayedJump n x} := by
  intro hMeasurable
  have hτle (x : ℝ) : leastGE delayedJump 0 x ≤ ((0 : ℕ) : WithTop ℕ) := by
    rw [leastGE_zero_eq_const]
    exact le_rfl
  have hSpaceLe : isStoppingTime_leastGE_zero.measurableSpace ≤
      (Filtration.natural delayedJump stronglyMeasurable_delayedJump) 0 :=
    isStoppingTime_leastGE_zero.measurableSpace_le_of_le_const hτle
  rw [natural_delayedJump_zero] at hSpaceLe
  have hSpaceBot : isStoppingTime_leastGE_zero.measurableSpace = ⊥ :=
    le_antisymm hSpaceLe bot_le
  have hEvent : {x | ∃ n, (5 : ℝ) < delayedJump n x} = {x : ℝ | 0 < x} := by
    ext x
    exact exists_five_lt_delayedJump_iff x
  rw [hSpaceBot, hEvent, MeasurableSpace.measurableSet_bot_iff] at hMeasurable
  rcases hMeasurable with hEmpty | hUniv
  · have hOne : (1 : ℝ) ∈ ({x : ℝ | 0 < x} : Set ℝ) := by norm_num
    simp [hEmpty] at hOne
  · have hZero : (0 : ℝ) ∈ ({x : ℝ | 0 < x} : Set ℝ) := by simp [hUniv]
    simp at hZero

end MeasureTheory.HittingTimeCounterexample
