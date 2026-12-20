/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Logic.Function.Iterate

/-!
# The Euclidean algorithm on natural numbers

The algorithm repeats the step `(x, y) ↦ (y, x % y)` until the second coordinate
is zero. For `0 < a` and `b ≤ a`, the terminal state from `(a, b)` is
`(Nat.gcd a b, 0)`. The evaluator and iteration counter use `b` as a sufficient
step budget.

The iteration count is at most `1 + 2 * Nat.log2 a`. The logarithmic bound
comes from the fact that two steps bring the first coordinate down to at most
half its previous value, whenever both steps are taken.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 1.5.
-/

@[expose] public section

/-- A Euclidean-algorithm input consists of naturals `a` and `b` with `0 < a` and `b ≤ a`. -/
structure EuclideanInput where
  a : ℕ
  b : ℕ
  a_pos : 0 < a
  b_le_a : b ≤ a

namespace Nat

/-- One Euclidean step sends `(x, y)` to `(y, x % y)`. -/
def euclideanStep : ℕ × ℕ → ℕ × ℕ
  | (x, y) => (y, x % y)

/-- An explicit fuelled loop counter for the Euclidean iteration on natural-number states. -/
def euclideanIterationCount : ℕ → ℕ × ℕ → ℕ
  | 0, _ => 0
  | _ + 1, (_, 0) => 0
  | fuel + 1, state@(_, _ + 1) => 1 + euclideanIterationCount fuel (euclideanStep state)

/-- An explicit fuelled terminal-state evaluator for the Euclidean iteration on natural-number
states. -/
def euclideanTerminalState : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, state => state
  | _ + 1, state@(_, 0) => state
  | fuel + 1, state@(_, _ + 1) => euclideanTerminalState fuel (euclideanStep state)

/-- The fuelled terminal state is obtained by iterating the step the number of times counted by the
fuelled loop counter. -/
private theorem euclideanTerminalState_eq_iterate
    (fuel : ℕ) (state : ℕ × ℕ) :
    euclideanTerminalState fuel state = (euclideanStep^[euclideanIterationCount fuel state]) state := by
  -- Induction on fuel keeps the evaluator and counter synchronized through each active step.
  induction fuel generalizing state with
  | zero =>
      simp [euclideanTerminalState, euclideanIterationCount]
  | succ fuel ih =>
      rcases state with ⟨x, y⟩
      cases y with
      | zero =>
          simp [euclideanTerminalState, euclideanIterationCount]
      | succ y =>
          simp only [euclideanTerminalState, euclideanIterationCount]
          rw [Nat.add_comm 1, Function.iterate_succ_apply]
          exact ih (euclideanStep (x, y + 1))

/-- If `y ≤ fuel`, the Euclidean iteration from `(x, y)` reaches `(Nat.gcd x y, 0)`. -/
theorem euclideanTerminalState_eq_gcd_zero_of_le
    (x y fuel : ℕ) (hy : y ≤ fuel) :
    euclideanTerminalState fuel (x, y) = (Nat.gcd x y, 0) := by
  -- Strong induction follows the strictly decreasing remainder in each Euclidean step.
  induction y using Nat.strong_induction_on generalizing x fuel with
  | h y ih =>
      cases y with
      | zero =>
          cases fuel with
          | zero =>
              simp [euclideanTerminalState]
          | succ fuel =>
              simp [euclideanTerminalState]
      | succ y =>
          cases fuel with
          | zero =>
              cases hy
          | succ fuel =>
              have hfuel : y ≤ fuel := Nat.le_of_succ_le_succ hy
              have hmod_lt : x % (y + 1) < y + 1 := Nat.mod_lt _ (Nat.succ_pos _)
              have hmod_le : x % (y + 1) ≤ fuel :=
                (Nat.le_of_lt_succ hmod_lt).trans hfuel
              calc
                euclideanTerminalState (fuel + 1) (x, y + 1) =
                    euclideanTerminalState fuel (y + 1, x % (y + 1)) := by
                  rfl
                _ = (Nat.gcd (y + 1) (x % (y + 1)), 0) :=
                  ih (x % (y + 1)) hmod_lt (y + 1) fuel hmod_le
                _ = (Nat.gcd (x % (y + 1)) (y + 1), 0) := by
                  rw [Nat.gcd_comm]
                _ = (Nat.gcd (y + 1) x, 0) := by
                  rw [← Nat.gcd_rec]
                _ = (Nat.gcd x (y + 1), 0) := by
                  rw [Nat.gcd_comm]

/-- When `0 < y ≤ x`, the remainder of `x` by `y` is at most half of `x`. -/
private theorem mod_le_half_of_pos_of_le {x y : ℕ} (hy : 0 < y) (hyx : y ≤ x) :
    x % y ≤ x / 2 := by
  -- If `y` is already at most half of `x`, use the strict remainder bound directly.
  by_cases hhalf : y ≤ x / 2
  · exact (Nat.mod_lt x hy).le.trans hhalf
  · -- Otherwise `x` lies below `2 * y`, so one subtraction computes the remainder.
    have htwo_pos : 0 < 2 := by
      omega
    have hx_lt : x < y * 2 := by
      exact (Nat.div_lt_iff_lt_mul htwo_pos).mp (Nat.lt_of_not_ge hhalf)
    have hsub_lt : x - y < y := by
      omega
    rw [Nat.mod_eq_sub_mod hyx, Nat.mod_eq_of_lt hsub_lt]
    omega

/-- Doubling domination gives a one-step decrease of the binary logarithmic rank. -/
private theorem log2_succ_le_of_two_mul_le {r x : ℕ} (hr : 0 < r) (hrx : 2 * r ≤ x) :
    Nat.log2 r + 1 ≤ Nat.log2 x := by
  -- Rewrite the successor rank as the logarithm of a doubled argument, then use monotonicity.
  calc
    Nat.log2 r + 1 = Nat.log 2 (r * 2) := by
      rw [Nat.log2_eq_log_two, Nat.log_mul_base Nat.one_lt_two (ne_of_gt hr)]
    _ = Nat.log 2 (2 * r) := by
      rw [Nat.mul_comm]
    _ ≤ Nat.log 2 x := Nat.log_mono_right hrx
    _ = Nat.log2 x := by
      rw [Nat.log2_eq_log_two]

/-- The fuelled Euclidean loop has length at most twice the binary logarithmic rank plus one. -/
private theorem euclideanIterationCount_le_log2
    (x y fuel : ℕ) (hyx : y ≤ x) :
    euclideanIterationCount fuel (x, y) ≤ 1 + 2 * Nat.log2 x := by
  -- Strong induction controls two Euclidean steps by the halving remainder invariant.
  induction x using Nat.strong_induction_on generalizing y fuel with
  | h x ih =>
      cases fuel with
      | zero =>
          simp [euclideanIterationCount]
      | succ fuel =>
          cases y with
          | zero =>
              simp [euclideanIterationCount]
          | succ y =>
              cases fuel with
              | zero =>
                  simp [euclideanIterationCount]
              | succ fuel =>
                  by_cases hr : x % (y + 1) = 0
                  · simp [euclideanIterationCount, euclideanStep, hr]
                  · have hr_pos : 0 < x % (y + 1) := Nat.pos_of_ne_zero hr
                    have hr_lt : x % (y + 1) < x :=
                      (Nat.mod_lt x (Nat.succ_pos y)).trans_le hyx
                    have hnext_le : (y + 1) % (x % (y + 1)) ≤ x % (y + 1) :=
                      (Nat.mod_lt (y + 1) hr_pos).le
                    have hrecursive :=
                      ih (x % (y + 1)) hr_lt ((y + 1) % (x % (y + 1))) fuel hnext_le
                    have hhalf : x % (y + 1) ≤ x / 2 :=
                      mod_le_half_of_pos_of_le (Nat.succ_pos y) hyx
                    have hdouble : 2 * (x % (y + 1)) ≤ x := by
                      omega
                    have hlog : Nat.log2 (x % (y + 1)) + 1 ≤ Nat.log2 x :=
                      log2_succ_le_of_two_mul_le hr_pos hdouble
                    obtain ⟨r, hr_eq⟩ := Nat.exists_eq_succ_of_ne_zero hr
                    rw [hr_eq] at hrecursive hlog
                    simp only [euclideanIterationCount, euclideanStep]
                    rw [hr_eq]
                    simp only [euclideanIterationCount, euclideanStep]
                    simp only [Nat.succ_eq_add_one] at hrecursive hlog ⊢
                    omega

end Nat

namespace EuclideanInput

/-- Construct a Euclidean-algorithm input from explicit inequalities `0 < a` and `b ≤ a`. -/
def ofLE (a b : ℕ) (a_pos : 0 < a) (b_le_a : b ≤ a) : EuclideanInput :=
  ⟨a, b, a_pos, b_le_a⟩

/-- The initial Euclidean-algorithm state attached to `input`. -/
def initialState (input : EuclideanInput) : ℕ × ℕ :=
  (input.a, input.b)

/-- The number of Euclidean iterations performed on `input` before the second component becomes
`0`. -/
def iterationCount (input : EuclideanInput) : ℕ :=
  Nat.euclideanIterationCount input.b input.initialState

/-- The terminal Euclidean-algorithm state reached from `input`. -/
def terminalState (input : EuclideanInput) : ℕ × ℕ :=
  Nat.euclideanTerminalState input.b input.initialState

/-- The terminal state is the result of iterating `euclideanStep` exactly `input.iterationCount`
times from `input.initialState`. -/
theorem terminalState_def (input : EuclideanInput) :
    input.terminalState =
      (Nat.euclideanStep^[input.iterationCount]) input.initialState := by
  -- Specialize the synchronized fuelled-loop interface to the input's initial state and fuel.
  exact Nat.euclideanTerminalState_eq_iterate input.b input.initialState

/-- The Euclidean algorithm on `input` terminates at `(Nat.gcd input.a input.b, 0)`. -/
theorem terminalState_eq_gcd_zero (input : EuclideanInput) :
    input.terminalState = (Nat.gcd input.a input.b, 0) := by
  -- Initial fuel equals `input.b`, so the general fuel invariant applies directly.
  exact Nat.euclideanTerminalState_eq_gcd_zero_of_le input.a input.b input.b le_rfl

/-- For natural inputs `a` and `b` with `0 < a` and `b ≤ a`, the Euclidean algorithm
terminates at `(Nat.gcd a b, 0)`. -/
theorem terminalState_ofLE_eq_gcd_zero
    (a b : ℕ) (ha : 0 < a) (hb : b ≤ a) :
    (EuclideanInput.ofLE a b ha hb).terminalState = (Nat.gcd a b, 0) := by
  exact terminalState_eq_gcd_zero (ofLE a b ha hb)

/-- For natural inputs `a` and `b` with `0 < a` and `b ≤ a`, the first component of
the terminal Euclidean state is `Nat.gcd a b`. -/
theorem terminalState_fst_ofLE_eq_gcd
    (a b : ℕ) (ha : 0 < a) (hb : b ≤ a) :
    ((EuclideanInput.ofLE a b ha hb).terminalState).1 = Nat.gcd a b := by
  exact congrArg Prod.fst (terminalState_eq_gcd_zero (ofLE a b ha hb))

/-- The Euclidean algorithm on `input` performs at most `1 + 2 * Nat.log2 input.a` iterations. -/
theorem iterationCount_le_log2 (input : EuclideanInput) :
    input.iterationCount ≤ 1 + 2 * Nat.log2 input.a := by
  -- Apply the fuel-independent rank bound using the input invariant `b ≤ a`.
  exact Nat.euclideanIterationCount_le_log2 input.a input.b input.b input.b_le_a

/-- For natural inputs `a` and `b` with `0 < a` and `b ≤ a`, the Euclidean algorithm
performs at most `1 + 2 * Nat.log2 a` iterations. -/
theorem iterationCount_ofLE_le_log2
    (a b : ℕ) (ha : 0 < a) (hb : b ≤ a) :
    (EuclideanInput.ofLE a b ha hb).iterationCount ≤ 1 + 2 * Nat.log2 a := by
  exact iterationCount_le_log2 (ofLE a b ha hb)

end EuclideanInput

end
