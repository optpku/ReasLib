module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Algebra.Ring.Periodic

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

end ConsensusADMM
