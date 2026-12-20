/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Process.HittingTime
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Green function of a chain killed at first entrance

The killed Green function is the expected number of visits to a state before
first entrance into `A`, counting the entrance visit for targets in `A`.
Starting inside `A` gives a Kronecker delta at the initial state. For an exterior
start and a target in `A`, the Green function equals the mass at that target in
the first-entrance distribution. The module also defines almost-sure entrance
from every exterior state.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 19.
-/

set_option backward.isDefEq.respectTransparency false

public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory Classical

noncomputable section

namespace ProbabilityTheory

universe u v

variable {E : Type u} {Ω : Type v}

section EntranceTime

variable [MeasurableSpace Ω]

/-- The chain started from every state outside `A` hits `A` almost surely at the first entrance
time `τ_A = hittingAfter X A 1`. -/
@[expose]
def HitsSetAlmostSurely (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) (A : Set E) : Prop :=
  ∀ x : E, x ∉ A → (P x : Measure Ω) {ω | hittingAfter X A 1 ω < ⊤} = 1

-- Proof sketch: unfold `HitsSetAlmostSurely`; this is exactly the pointwise almost-sure finiteness
-- of the first entrance time into `A` from every starting state outside `A`.
/-- Hitting `A` almost surely means that `τ_A` is finite with probability `1` from every state in
`E \ A`. -/
theorem hitsSetAlmostSurely_iff (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) (A : Set E) :
    HitsSetAlmostSurely P X A ↔
      ∀ x : E, x ∉ A → (P x : Measure Ω) {ω | hittingAfter X A 1 ω < ⊤} = 1 :=
  Iff.rfl

end EntranceTime

section KilledGreenFunction

variable [MeasurableSpace Ω]

/-- The pathwise visit count of the chain killed on entering `A`. If the initial state `x` already
lies in `A`, only the time-`0` visit survives; if `x ∉ A` and `y ∈ A`, the only possible visit is
the entrance hit at time `hittingAfter X A 1`; if `x, y ∉ A`, this counts visits to `y` strictly
before the first entrance into `A`. -/
@[expose]
def killedVisitCount (X : ℕ → Ω → E) (A : Set E) (x y : E) (ω : Ω) : ℝ≥0∞ :=
  if x ∈ A then
    if x = y then 1 else 0
  else if y ∈ A then
    if hittingAfter X A 1 ω < ⊤ ∧ stoppedValue X (hittingAfter X A 1) ω = y then 1 else 0
  else
    Measure.count {n : ℕ | (n : ℕ∞) < hittingAfter X A 1 ω ∧ X n ω = y}

/-- The intrinsic Green function of the chain killed on first entrance into `A`, defined as the
expected value of `killedVisitCount`. -/
@[expose]
def killedGreenFunction
    (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) (A : Set E) (x y : E) : ℝ≥0∞ :=
  ∫⁻ ω, killedVisitCount X A x y ω ∂(P x : Measure Ω)

-- Proof sketch: if `x ∈ A`, then `killedVisitCount` is definitionally the constant Kronecker-delta
-- pathwise count, so its expectation is the same delta value.
/-- If the chain starts inside `A`, the killed Green function is the Kronecker delta at the
starting point. -/
theorem killedGreenFunction_eq_kroneckerDelta_of_mem
    (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) (A : Set E) {x y : E} (hx : x ∈ A) :
    killedGreenFunction P X A x y = if x = y then 1 else 0 := by
  -- Proof comment: once the starting point lies in `A`, the pathwise killed visit count is the
  -- constant Kronecker delta, so its expectation is the same constant.
  rw [killedGreenFunction]
  simp [killedVisitCount, hx]

-- Proof sketch: for `x ∉ A` and `y ∈ A`, the definition of `killedVisitCount` reduces pointwise
-- to the indicator of the event that the first entrance into `A` occurs at `y`; integrating that
-- indicator gives the corresponding entrance distribution.
/-- The event that the first entrance into `A` occurs at `y` is
measurable. -/
private lemma killedFirstEntranceEvent_measurable
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (X : ℕ → Ω → E) (A : Set E) (y : E) (hX : ∀ n : ℕ, Measurable (X n)) :
    MeasurableSet
      {ω | hittingAfter X A 1 ω < ⊤ ∧
          stoppedValue X (hittingAfter X A 1) ω = y} := by
  let τ : Ω → ℕ∞ := hittingAfter X A 1
  have hτ_le_meas : ∀ k : ℕ, MeasurableSet {ω | τ ω ≤ k} := by
    intro k
    -- Proof comment: `τ ≤ k` means that some time between `1` and `k` already lies in `A`, so
    -- this set is a countable union of measurable coordinate preimages.
    have hEq : {ω | τ ω ≤ k} = ⋃ j, ⋃ _ : j ∈ Set.Icc 1 k, X j ⁻¹' A := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_Icc, exists_prop]
      exact hittingAfter_le_iff (u := X) (s := A) (n := 1) (ω := ω) (i := k)
    simpa [hEq] using MeasurableSet.iUnion fun j =>
      MeasurableSet.iUnion fun _ =>
        (hX j) (show MeasurableSet A from MeasurableSet.of_discrete)
  let slice : ℕ → Set Ω := fun n ↦ {ω | τ ω = n + 1 ∧ X (n + 1) ω = y}
  have hslice_meas : ∀ n : ℕ, MeasurableSet (slice n) := by
    intro n
    have hτ_eq_meas : MeasurableSet {ω | τ ω = n + 1} := by
      -- Proof comment: in `ℕ∞`, equality with `n + 1` is the difference between the two lower
      -- sets `{τ ≤ n + 1}` and `{τ ≤ n}`.
      have hEq :
          {ω | τ ω = n + 1} = {ω | τ ω ≤ n + 1} \ {ω | τ ω ≤ n} := by
        ext ω
        constructor
        · intro hω
          have hω' : τ ω = n + 1 := by simpa using hω
          refine ⟨?_, ?_⟩
          · show τ ω ≤ n + 1
            simpa [hω']
          have hnot : ¬ ((n + 1 : ℕ∞) ≤ n) := by
            exact_mod_cast Nat.not_succ_le_self n
          · show ¬ τ ω ≤ n
            simpa [hω'] using hnot
        · intro hω
          by_cases htop : τ ω = ⊤
          · exfalso
            have hnot_top : ((n : ℕ∞) + 1) ≠ ⊤ := by
              intro h
              cases h
            exact hnot_top (by simpa [Set.mem_ofPred_eq, htop] using hω.1)
          · lift τ ω to ℕ using htop with m hm
            have hm_le : m ≤ n + 1 := by
              have hm_le' : ((m : ℕ) : ℕ∞) ≤ n + 1 := by
                simpa [Set.mem_ofPred_eq, hm] using hω.1
              exact_mod_cast hm_le'
            have hm_nle : ¬ m ≤ n := by
              have hm_nle' : ¬ (((m : ℕ) : ℕ∞) ≤ n) := by
                simpa [Set.mem_ofPred_eq, hm] using hω.2
              exact_mod_cast hm_nle'
            have hm_eq : m = n + 1 := by omega
            simpa [hm_eq] using hm.symm
      rw [hEq]
      exact (hτ_le_meas (n + 1)).diff (hτ_le_meas n)
    -- Proof comment: each exact first-hit slice also records the value `X (n + 1)`, so the slice
    -- event is an intersection of two measurable sets.
    refine hτ_eq_meas.inter ?_
    change MeasurableSet (X (n + 1) ⁻¹' ({y} : Set E))
    exact (hX (n + 1)) (by simp)
  have hEq :
      {ω | τ ω < ⊤ ∧ stoppedValue X τ ω = y} = ⋃ n : ℕ, slice n := by
    ext ω
    constructor
    · intro hω
      have hτ_ne_top : τ ω ≠ ⊤ := ne_of_lt hω.1
      lift τ ω to ℕ using hτ_ne_top with m hm
      have hm_pos : 0 < m := by
        have hle : (1 : ℕ∞) ≤ τ ω := by
          exact le_hittingAfter (u := X) (s := A) (n := 1) ω
        have hm_one : 1 ≤ m := by
          have hm_one' : (1 : ℕ∞) ≤ m := by
            simpa [hm] using hle
          exact_mod_cast hm_one'
        exact Nat.succ_le_iff.mp hm_one
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
      have hτ_eq : τ ω = n + 1 := by
        simpa using hm.symm
      refine Set.mem_iUnion.2 ⟨n, ?_⟩
      refine ⟨hτ_eq, ?_⟩
      calc
        X (n + 1) ω = X (((n : ℕ∞) + 1).untopA) ω := by
          rfl
        _ = stoppedValue X τ ω := by
          simp [stoppedValue, hτ_eq]
        _ = y := hω.2
    · intro hω
      rcases Set.mem_iUnion.1 hω with ⟨n, hn⟩
      refine ⟨?_, ?_⟩
      · rw [hn.1]
        simp
      · calc
          stoppedValue X τ ω = X (n + 1) ω := by
            rw [stoppedValue, hn.1]
            rfl
          _ = y := hn.2
  change MeasurableSet {ω | τ ω < ⊤ ∧ stoppedValue X τ ω = y}
  rw [hEq]
  exact MeasurableSet.iUnion hslice_meas

/-- If `x ∉ A` and `y ∈ A`, the killed Green function at `(x, y)` is the probability that the
first entrance into `A` occurs at `y`. -/
theorem killedGreenFunction_eq_firstEntranceMeasure
    [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) (A : Set E)
    {x y : E} (hX : ∀ n : ℕ, Measurable (X n)) (hx : x ∉ A) (hy : y ∈ A) :
    killedGreenFunction P X A x y =
      (P x : Measure Ω)
        {ω | hittingAfter X A 1 ω < ⊤ ∧
            stoppedValue X (hittingAfter X A 1) ω = y} := by
  have hmeas :
      MeasurableSet
        {ω | hittingAfter X A 1 ω < ⊤ ∧
            stoppedValue X (hittingAfter X A 1) ω = y} :=
    killedFirstEntranceEvent_measurable (X := X) (A := A) y hX
  -- Proof comment: for `x ∉ A` and `y ∈ A`, the killed visit count is exactly the indicator of
  -- the first-entrance event at `y`, so its lower integral is the measure of that event.
  rw [killedGreenFunction]
  simpa [killedVisitCount, hx, hy, Set.indicator] using
    (lintegral_indicator_one
      (μ := (P x : Measure Ω))
      (s := {ω | hittingAfter X A 1 ω < ⊤ ∧
        stoppedValue X (hittingAfter X A 1) ω = y}) hmeas)

end KilledGreenFunction

end ProbabilityTheory
