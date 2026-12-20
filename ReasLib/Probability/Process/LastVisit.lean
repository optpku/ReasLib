/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Process.Stopping

/-!
# Last visit times

The last visit time of a discrete-time process to a set is the supremum of
its visit times in `WithTop ℕ`. It is at most `n` exactly when every visit
occurs by time `n`. A two-point example gives an adapted process whose
last visit time to a measurable set fails the stopping-time criterion
at time zero.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 9.
-/

public section

namespace MeasureTheory

noncomputable section

universe u

variable {Ω E : Type*}

/-- The last visit time of a discrete-time process to the set `K`, written as the supremum of the
visit times and taking values in `WithTop ℕ` so that infinitely many visits yield `⊤`. -/
@[expose] def lastVisitTime (X : ℕ → Ω → E) (K : Set E) : Ω → WithTop ℕ :=
  fun ω ↦ sSup ((fun n : ℕ ↦ (n : WithTop ℕ)) '' {n | X n ω ∈ K})

/-- The last visit time is at most `n` exactly when every visit to `K` occurs by time `n`. -/
theorem lastVisitTime_le_iff {Ω E : Type*} {X : ℕ → Ω → E} {K : Set E} {ω : Ω}
    {n : ℕ} : lastVisitTime X K ω ≤ (n : WithTop ℕ) ↔ ∀ j : ℕ, X j ω ∈ K → j ≤ n := by
  rw [lastVisitTime, sSup_le_iff]
  constructor
  · intro h j hj
    exact WithTop.coe_le_coe.mp (h _ ⟨j, hj, rfl⟩)
  · rintro h _ ⟨j, hj, rfl⟩
    exact WithTop.coe_le_coe.mpr (h j hj)

namespace LastVisitCounterexample

/-- The two-point sample space consists of the two Boolean branches in an arbitrary universe. -/
private abbrev twoPointSpace : Type u := ULift.{u} Bool

/-- The ambient σ-algebra on the two-point space is the full one. -/
private abbrev fullMeasurableSpace : MeasurableSpace twoPointSpace := ⊤

/-- The filtration is trivial at time `0` and full after time `0`. -/
private abbrev stepFiltrationSeq : ℕ → MeasurableSpace twoPointSpace
  | 0 => ⊥
  | _ + 1 => ⊤

/-- The step filtration sequence is monotone. -/
private theorem stepFiltrationSeq_mono : Monotone stepFiltrationSeq := by
  intro i j hij
  -- Only the transition from time `0` to later times changes the σ-algebra.
  cases i with
  | zero =>
      cases j with
      | zero =>
          simp [stepFiltrationSeq]
      | succ j =>
          simp [stepFiltrationSeq]
  | succ i =>
      cases j with
      | zero =>
          exact False.elim (Nat.not_succ_le_zero _ hij)
      | succ j =>
          simp [stepFiltrationSeq]

/-- Every level of the step filtration is contained in the ambient
σ-algebra. -/
private theorem stepFiltrationSeq_le (n : ℕ) : stepFiltrationSeq n ≤ fullMeasurableSpace := by
  -- The ambient measurable space is `⊤`, so containment is immediate.
  simp [stepFiltrationSeq, fullMeasurableSpace]

/-- The two-point filtration is trivial at time zero and full at all positive times. -/
private def stepFiltration : Filtration ℕ fullMeasurableSpace :=
  ⟨stepFiltrationSeq, stepFiltrationSeq_mono, stepFiltrationSeq_le⟩

/-- The filtration is trivial at time `0`. -/
@[simp] private theorem stepFiltration_zero : stepFiltration 0 = ⊥ := rfl

/-- The filtration becomes full at every positive time. -/
@[simp] private theorem stepFiltration_succ (n : ℕ) : stepFiltration (n + 1) = ⊤ := rfl

/-- The process hits `0` at time `0` on both branches and once more at
time `1` only on the `true` branch. -/
private def lastVisitProcess (n : ℕ) (ω : twoPointSpace) : ℝ :=
  if n = 0 then 0 else if n = 1 ∧ ω.down = true then 0 else 1

/-- The process with a constant initial value is adapted to the step filtration. -/
private theorem counterexampleAdapted : Adapted stepFiltration lastVisitProcess := by
  intro n
  cases n with
  | zero =>
      -- At time `0`, the process is constant, so measurability is immediate.
      have hconst : lastVisitProcess 0 = fun _ : twoPointSpace ↦ (0 : ℝ) := by
        ext ω
        simp [lastVisitProcess]
      rw [hconst]
      exact measurable_const
  | succ n =>
      -- After time `0`, the filtration is `⊤`, so every function is measurable.
      change Measurable[stepFiltration (n + 1)] (lastVisitProcess (n + 1))
      rw [stepFiltration_succ]
      exact measurable_from_top

/-- The last-visit time of the explicit process to the set `{0}`. -/
private abbrev counterexampleLastVisitTime : twoPointSpace → WithTop ℕ :=
  lastVisitTime lastVisitProcess ({0} : Set ℝ)

/-- The false branch visits `{0}` only at time `0`, while the true
branch visits `{0}` at times `0` and `1`. -/
private theorem lastVisitTime_counterexample_values :
    counterexampleLastVisitTime (ULift.up false : twoPointSpace) = 0 ∧
      counterexampleLastVisitTime (ULift.up true : twoPointSpace) = 1 := by
  constructor
  · -- On the false branch, the visit set is exactly `{0}`.
    have hVisits :
        {n | lastVisitProcess n (ULift.up false) ∈ ({0} : Set ℝ)} = ({0} : Set ℕ) := by
      ext n
      cases n with
      | zero =>
          simp [lastVisitProcess]
      | succ n =>
          cases n with
          | zero =>
              simp [lastVisitProcess]
          | succ n =>
              simp [lastVisitProcess]
    unfold counterexampleLastVisitTime lastVisitTime
    rw [hVisits]
    simp
  · -- On the true branch, the visit set is exactly `{0, 1}`.
    have hVisits :
        {n | lastVisitProcess n (ULift.up true) ∈ ({0} : Set ℝ)} = ({0, 1} : Set ℕ) := by
      ext n
      cases n with
      | zero =>
          simp [lastVisitProcess]
      | succ n =>
          cases n with
          | zero =>
              simp [lastVisitProcess]
          | succ n =>
              simp [lastVisitProcess]
    have hImage :
        ((fun n : ℕ ↦ (n : WithTop ℕ)) '' ({0, 1} : Set ℕ)) =
          ({(0 : WithTop ℕ), 1} : Set (WithTop ℕ)) := by
      ext x
      constructor
      · rintro ⟨n, hn, rfl⟩
        simpa using hn
      · intro hx
        rcases hx with rfl | rfl
        · exact ⟨0, by simp, rfl⟩
        · exact ⟨1, by simp, rfl⟩
    unfold counterexampleLastVisitTime lastVisitTime
    rw [hVisits]
    rw [hImage]
    simp [sSup_insert, sSup_singleton]

/-- The event `{ω | lastVisitTime X {0} ω ≤ 0}` is exactly the singleton
containing the branch that does not revisit `0` at time `1`. -/
private theorem lastVisitTime_le_zero_eq_singleton :
    {ω : twoPointSpace.{u} | counterexampleLastVisitTime ω ≤ 0} =
      {(ULift.up false : twoPointSpace.{u})} := by
  have hValues :
      counterexampleLastVisitTime (ULift.up false : twoPointSpace.{u}) = 0 ∧
        counterexampleLastVisitTime (ULift.up true : twoPointSpace.{u}) = 1 :=
    lastVisitTime_counterexample_values
  ext ⟨b⟩
  cases b
  · change counterexampleLastVisitTime (ULift.up false : twoPointSpace.{u}) ≤ 0 ↔ _
    rw [hValues.1] <;> simp
  · change counterexampleLastVisitTime (ULift.up true : twoPointSpace.{u}) ≤ 0 ↔ _
    rw [hValues.2] <;> simp

end LastVisitCounterexample

/-- The last visit time `sup {t | X_t ∈ K}` of an adapted discrete-time process into
a measurable set need not be a stopping time in general. -/
theorem exists_lastVisitTime_not_isStoppingTime :
    ∃ (Ω : Type u) (m : MeasurableSpace Ω) (ℱ : Filtration ℕ m) (X : ℕ → Ω → ℝ) (K : Set ℝ),
      Adapted ℱ X ∧ MeasurableSet K ∧ ¬ IsStoppingTime ℱ (lastVisitTime X K) := by
  refine ⟨LastVisitCounterexample.twoPointSpace, LastVisitCounterexample.fullMeasurableSpace,
    LastVisitCounterexample.stepFiltration, LastVisitCounterexample.lastVisitProcess,
    ({0} : Set ℝ), LastVisitCounterexample.counterexampleAdapted, measurableSet_singleton 0, ?_⟩
  intro hStopping
  -- The stopping-time criterion at time `0` forces the time-0 event to be measurable
  -- in the trivial σ-algebra.
  have hMeasurable :
      MeasurableSet[LastVisitCounterexample.stepFiltration 0]
        {ω | lastVisitTime LastVisitCounterexample.lastVisitProcess ({0} : Set ℝ) ω ≤ 0} :=
    hStopping.measurableSet_le 0
  -- Rewriting identifies this event with a nontrivial singleton.
  rw [LastVisitCounterexample.lastVisitTime_le_zero_eq_singleton,
    LastVisitCounterexample.stepFiltration_zero,
    MeasurableSpace.measurableSet_bot_iff] at hMeasurable
  rcases hMeasurable with hEmpty | hUniv
  · have :
        (ULift.up false : LastVisitCounterexample.twoPointSpace) ∈
          ({ULift.up false} : Set LastVisitCounterexample.twoPointSpace) := by
      simp
    rw [hEmpty] at this
    simp at this
  · have :
        (ULift.up true : LastVisitCounterexample.twoPointSpace) ∈
          (Set.univ : Set LastVisitCounterexample.twoPointSpace) := by
      simp
    rw [← hUniv] at this
    simp at this

end

end MeasureTheory
