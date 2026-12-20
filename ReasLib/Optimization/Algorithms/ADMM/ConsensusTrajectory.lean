/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Nat.Find

/-!
# Unit-penalty consensus ADMM trajectories

A trajectory for the consensus constraint `x = y` alternately minimizes
the two augmented block objectives and updates the multiplier by the
relaxation parameter times the new residual. Global uniqueness of the
finite block minimizers implies uniqueness of each block update along a
trajectory.

The module also studies periods of the combined post-update state.
Whenever it has a positive period, its least positive period divides
every positive period.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace ConsensusADMM

/-- A unit-penalty consensus ADMM trajectory with multiplier step size `γ`.
The block conditions assert global minimization and require both attained
objective values to differ from `⊤`, followed by the relaxed multiplier update. -/
def IsTrajectory {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (γ : ℝ) (f g : E → EReal) (x y dual : ℕ → E) : Prop :=
  ∀ k,
    (∀ z,
      f (x (k + 1)) +
          ((inner ℝ (dual k) (x (k + 1) - y k) + ‖x (k + 1) - y k‖ ^ 2 / 2 : ℝ) : EReal) ≤
        f z + ((inner ℝ (dual k) (z - y k) + ‖z - y k‖ ^ 2 / 2 : ℝ) : EReal)) ∧
    (∀ z,
      g (y (k + 1)) +
          ((inner ℝ (dual k) (x (k + 1) - y (k + 1)) +
              ‖x (k + 1) - y (k + 1)‖ ^ 2 / 2 : ℝ) : EReal) ≤
        g z + ((inner ℝ (dual k) (x (k + 1) - z) + ‖x (k + 1) - z‖ ^ 2 / 2 : ℝ) : EReal)) ∧
    f (x (k + 1)) ≠ ⊤ ∧ g (y (k + 1)) ≠ ⊤ ∧
    dual (k + 1) = dual k + γ • (x (k + 1) - y (k + 1))

/-- The trajectory predicate is equivalent to the two block minimizations,
both attained objective values differing from `⊤`, and the relaxed multiplier recurrence. -/
theorem trajectory_iff {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ} {f g : E → EReal} {x y dual : ℕ → E} :
    IsTrajectory γ f g x y dual ↔
      ∀ k,
        (∀ z,
          f (x (k + 1)) +
              ((inner ℝ (dual k) (x (k + 1) - y k) + ‖x (k + 1) - y k‖ ^ 2 / 2 : ℝ) : EReal) ≤
            f z + ((inner ℝ (dual k) (z - y k) + ‖z - y k‖ ^ 2 / 2 : ℝ) : EReal)) ∧
        (∀ z,
          g (y (k + 1)) +
              ((inner ℝ (dual k) (x (k + 1) - y (k + 1)) +
                  ‖x (k + 1) - y (k + 1)‖ ^ 2 / 2 : ℝ) : EReal) ≤
            g z + ((inner ℝ (dual k) (x (k + 1) - z) + ‖x (k + 1) - z‖ ^ 2 / 2 : ℝ) : EReal)) ∧
        f (x (k + 1)) ≠ ⊤ ∧ g (y (k + 1)) ≠ ⊤ ∧
        dual (k + 1) = dual k + γ • (x (k + 1) - y (k + 1)) := by
  -- Unfolding the trajectory predicate exposes exactly the displayed conjunction.
  rfl

/-- At each step and for each block, every trial point with subproblem value at most
the value at the chosen update equals that update. -/
def HasUniqueUpdates {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f g : E → EReal) (x y dual : ℕ → E) : Prop :=
  ∀ k,
    (∀ z,
      f z + ((inner ℝ (dual k) (z - y k) + ‖z - y k‖ ^ 2 / 2 : ℝ) : EReal) ≤
          f (x (k + 1)) +
            ((inner ℝ (dual k) (x (k + 1) - y k) + ‖x (k + 1) - y k‖ ^ 2 / 2 : ℝ) : EReal) →
        z = x (k + 1)) ∧
    (∀ z,
      g z + ((inner ℝ (dual k) (x (k + 1) - z) + ‖x (k + 1) - z‖ ^ 2 / 2 : ℝ) : EReal) ≤
          g (y (k + 1)) +
            ((inner ℝ (dual k) (x (k + 1) - y (k + 1)) +
                ‖x (k + 1) - y (k + 1)‖ ^ 2 / 2 : ℝ) : EReal) →
        z = y (k + 1))

/-- Unique block updates are equivalent to the two comparison tests: a trial point
whose subproblem value is at most the chosen update's value must equal that update. -/
theorem uniqueUpdates_iff {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : E → EReal} {x y dual : ℕ → E} :
    HasUniqueUpdates f g x y dual ↔
      ∀ k,
        (∀ z,
          f z + ((inner ℝ (dual k) (z - y k) + ‖z - y k‖ ^ 2 / 2 : ℝ) : EReal) ≤
              f (x (k + 1)) +
                ((inner ℝ (dual k) (x (k + 1) - y k) +
                    ‖x (k + 1) - y k‖ ^ 2 / 2 : ℝ) : EReal) →
            z = x (k + 1)) ∧
        (∀ z,
          g z + ((inner ℝ (dual k) (x (k + 1) - z) + ‖x (k + 1) - z‖ ^ 2 / 2 : ℝ) : EReal) ≤
              g (y (k + 1)) +
                ((inner ℝ (dual k) (x (k + 1) - y (k + 1)) +
                    ‖x (k + 1) - y (k + 1)‖ ^ 2 / 2 : ℝ) : EReal) →
            z = y (k + 1)) := by
  -- Unfolding unique updates exposes the two displayed uniqueness conditions.
  rfl

/-- Both unit-penalty consensus ADMM block objectives have a unique finite global
minimizer for every fixed value of the other block and multiplier. -/
def HasUniqueBlockMinimizers {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f g : E → EReal) : Prop :=
  (∀ y dual, ∃! x,
      f x ≠ ⊤ ∧ f x ≠ ⊥ ∧
        ∀ z,
          f x + ((inner ℝ dual (x - y) + ‖x - y‖ ^ 2 / 2 : ℝ) : EReal) ≤
            f z + ((inner ℝ dual (z - y) + ‖z - y‖ ^ 2 / 2 : ℝ) : EReal)) ∧
    ∀ x dual, ∃! y,
      g y ≠ ⊤ ∧ g y ≠ ⊥ ∧
        ∀ z,
          g y + ((inner ℝ dual (x - y) + ‖x - y‖ ^ 2 / 2 : ℝ) : EReal) ≤
            g z + ((inner ℝ dual (x - z) + ‖x - z‖ ^ 2 / 2 : ℝ) : EReal)

/-- Global uniqueness of the two block minimizers expands to the two augmented
objective minimization statements. -/
theorem uniqueBlockMinimizers_iff {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : E → EReal} :
    HasUniqueBlockMinimizers f g ↔
      (∀ y dual, ∃! x,
          f x ≠ ⊤ ∧ f x ≠ ⊥ ∧
            ∀ z,
              f x + ((inner ℝ dual (x - y) + ‖x - y‖ ^ 2 / 2 : ℝ) : EReal) ≤
                f z + ((inner ℝ dual (z - y) + ‖z - y‖ ^ 2 / 2 : ℝ) : EReal)) ∧
        ∀ x dual, ∃! y,
          g y ≠ ⊤ ∧ g y ≠ ⊥ ∧
            ∀ z,
              g y + ((inner ℝ dual (x - y) + ‖x - y‖ ^ 2 / 2 : ℝ) : EReal) ≤
                g z + ((inner ℝ dual (x - z) + ‖x - z‖ ^ 2 / 2 : ℝ) : EReal) := by
  rfl

/-- A finite unique minimizer also excludes nonfinite competing minimizers. -/
private theorem unique_of_unique_finite_augmented {E : Type*}
    (f : E → EReal) (a : E → ℝ)
    (h : ∃! p, f p ≠ ⊤ ∧ f p ≠ ⊥ ∧
      ∀ t, f p + (a p : EReal) ≤ f t + (a t : EReal))
    {x z : E} (hx : ∀ t, f x + (a x : EReal) ≤ f t + (a t : EReal))
    (hz : f z + (a z : EReal) ≤ f x + (a x : EReal)) : z = x := by
  obtain ⟨p, hp, huniq⟩ := h
  have identify (t : E)
      (ht : ∀ v, f t + (a t : EReal) ≤ f v + (a v : EReal)) : t = p := by
    have heq : f t + (a t : EReal) = f p + (a p : EReal) :=
      le_antisymm (ht p) (hp.2.2 t)
    have htop : f t + (a t : EReal) ≠ ⊤ := by
      rw [heq]
      exact EReal.add_ne_top hp.1 (EReal.coe_ne_top _)
    have hbot : f t + (a t : EReal) ≠ ⊥ := by
      rw [heq]
      exact EReal.add_ne_bot_iff.mpr ⟨hp.2.1, EReal.coe_ne_bot _⟩
    exact huniq t ⟨(EReal.add_ne_top_iff_ne_top_left
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _)).mp htop,
      (EReal.add_ne_bot_iff.mp hbot).1, ht⟩
  exact (identify z (fun t ↦ hz.trans (hx t))).trans (identify x hx).symm

/-- Globally unique block minimizers make every update of any supplied trajectory unique. -/
theorem HasUniqueBlockMinimizers.hasUniqueUpdates {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f g : E → EReal}
    {γ : ℝ} {x y dual : ℕ → E} (hunique : HasUniqueBlockMinimizers f g)
    (htrajectory : IsTrajectory γ f g x y dual) : HasUniqueUpdates f g x y dual := by
  intro k
  constructor
  · intro z hz
    exact unique_of_unique_finite_augmented f
      (fun v ↦ inner ℝ (dual k) (v - y k) + ‖v - y k‖ ^ 2 / 2)
      (hunique.1 (y k) (dual k)) (htrajectory k).1 hz
  · intro z hz
    exact unique_of_unique_finite_augmented g
      (fun v ↦ inner ℝ (dual k) (x (k + 1) - v) + ‖x (k + 1) - v‖ ^ 2 / 2)
      (hunique.2 (x (k + 1)) (dual k)) (htrajectory k).2.1 hz

/-- The post-update state has period `N`, and `N` is at most every positive period.
The supplied period `N` may be zero. -/
def HasExactPeriod {E : Type u} (N : ℕ) (x y dual : ℕ → E) : Prop :=
  Function.Periodic (fun k ↦ (x (k + 1), y (k + 1), dual (k + 1))) N ∧
    ∀ n, 0 < n →
      Function.Periodic (fun k ↦ (x (k + 1), y (k + 1), dual (k + 1))) n → N ≤ n

/-- The exact-period predicate is equivalent to periodicity of the post-update state
with period `N` and the bound `N ≤ n` for every positive period `n`.
The supplied period `N` may be zero. -/
theorem exactPeriod_iff {E : Type u} {N : ℕ} {x y dual : ℕ → E} :
    HasExactPeriod N x y dual ↔
      Function.Periodic (fun k ↦ (x (k + 1), y (k + 1), dual (k + 1))) N ∧
        ∀ n, 0 < n →
          Function.Periodic (fun k ↦ (x (k + 1), y (k + 1), dual (k + 1))) n → N ≤ n := by
  -- Unfolding exact period exposes periodicity together with its minimality clause.
  rfl

/-- If the post-update state of three sequences has a positive period, its least
positive period divides that period. -/
theorem exists_exactPeriod_dvd_of_periodic {E : Type u} {x y dual : ℕ → E}
    {period : ℕ}
    (period_pos : 0 < period)
    (periodic : Function.Periodic (fun k ↦ (x (k + 1), y (k + 1), dual (k + 1))) period) :
    ∃ d : ℕ, 0 < d ∧ d ∣ period ∧ HasExactPeriod d x y dual := by
  classical
  let state : ℕ → E × E × E := fun k ↦ (x (k + 1), y (k + 1), dual (k + 1))
  let IsPositivePeriod : ℕ → Prop := fun n ↦ 0 < n ∧ Function.Periodic state n
  have exists_period : ∃ n, IsPositivePeriod n := ⟨period, period_pos, periodic⟩
  let d := Nat.find exists_period
  have d_spec : IsPositivePeriod d := Nat.find_spec exists_period
  have d_pos : 0 < d := d_spec.1
  have d_periodic : Function.Periodic state d := d_spec.2
  -- The remainder on division by the least positive period is itself a period:
  -- append enough `d`-steps to reach the known `period`-step.
  have remainder_periodic : Function.Periodic state (period % d) := by
    intro k
    calc
      state (k + period % d) = state ((k + period % d) + (period / d) * d) :=
        (d_periodic.nat_mul (period / d) (k + period % d)).symm
      _ = state (k + period) := by
        apply congrArg state
        rw [Nat.add_assoc, Nat.mul_comm (period / d) d, Nat.mod_add_div]
      _ = state k := periodic k
  have remainder_zero : period % d = 0 := by
    by_contra remainder_ne
    have remainder_pos : 0 < period % d := Nat.pos_of_ne_zero remainder_ne
    have d_le_remainder : d ≤ period % d :=
      Nat.find_min' exists_period ⟨remainder_pos, remainder_periodic⟩
    have remainder_lt : period % d < d := Nat.mod_lt period d_pos
    omega
  have d_dvd_period : d ∣ period := Nat.dvd_of_mod_eq_zero remainder_zero
  -- Minimality in `Nat.find` is exactly the lower-bound clause of exact period.
  have d_exact : HasExactPeriod d x y dual := by
    rw [exactPeriod_iff]
    refine ⟨d_periodic, ?_⟩
    intro n n_pos n_periodic
    exact Nat.find_min' exists_period ⟨n_pos, n_periodic⟩
  exact ⟨d, d_pos, d_dvd_period, d_exact⟩

end ConsensusADMM
