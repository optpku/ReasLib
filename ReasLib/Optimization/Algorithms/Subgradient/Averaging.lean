/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.Subgradient.Projected
public import ReasLib.Optimization.Problems.ConstrainedProblem
public import Mathlib.Analysis.Convex.Combination

/-!
# Step-size averages of projected subgradient iterates

The average through iteration `k` is the finite center of mass of the projected
iterates with weights given by their step sizes. Its normalizing factor is the
prefix sum `T_k = ∑_{n=0}^k t_n`.

When both normalizing factors are nonzero, the next average combines the previous
average with the new iterate using the weights `T_k / T_{k+1}` and
`t_{k+1} / T_{k+1}`.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
-/

@[expose] public section

universe u

noncomputable section

/-- The partial sums `T_k = ∑_{n=0}^k t_n` of the projected-subgradient stepsizes. -/
def projected_subgradient_stepsize_prefix_sum (t : ℕ → ℝ) (k : ℕ) : ℝ :=
  Finset.sum (Finset.range (k + 1)) fun n ↦ t n

namespace ProjectedSubgradientErgodicNotation

/-- Scoped notation for the projected-subgradient stepsize prefix sums `T_k = ∑_{n=0}^k t_n`. -/
scoped notation "T[" t "](" k ")" =>
  projected_subgradient_stepsize_prefix_sum t k

end ProjectedSubgradientErgodicNotation

open scoped ProjectedSubgradientErgodicNotation

section

variable (t : ℕ → ℝ)

/-- The initial stepsize prefix sum is `T_0 = t_0`. -/
@[simp] theorem projected_subgradient_stepsize_prefix_sum_zero :
    T[t](0) = t 0 := by
  simp [projected_subgradient_stepsize_prefix_sum]

-- Proof sketch: split the sum over `Finset.range (k + 2)` into the prefix
-- `Finset.range (k + 1)` and the last term `k + 1`.
/-- The stepsize prefix sums satisfy `T_{k+1} = T_k + t_{k+1}`. -/
theorem projected_subgradient_stepsize_prefix_sum_succ (k : ℕ) :
    T[t](k + 1) = T[t](k) + t (k + 1) := by
  simpa [projected_subgradient_stepsize_prefix_sum, Nat.add_assoc] using
    Finset.sum_range_succ (fun n ↦ t n) (k + 1)

end

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → EReal} {C XStar : Set E} {fOpt : ℝ}
variable (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
variable (g : ℕ → C → E) (t : ℕ → ℝ) (x0 : C)

/-- The stepsize-weighted average iterate
`x^[h_problem, g, t, x0](k) = T_k⁻¹ • ∑_{n=0}^k t_n x^n`, where `T_k = ∑_{n=0}^k t_n`,
used in the ergodic projected-subgradient rate. -/
def projected_subgradient_stepsize_average_iterate
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
    (g : ℕ → C → E) (t : ℕ → ℝ) (x0 : C) (k : ℕ) : E :=
  (projected_subgradient_stepsize_prefix_sum t k)⁻¹ •
    Finset.sum (Finset.range (k + 1)) fun n ↦
      t n •
        projected_subgradient_method_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex g t x0 n

namespace ProjectedSubgradientErgodicNotation

/-- Scoped notation for the projected-subgradient weighted averages. -/
scoped notation "x^[" h_problem ", " g ", " t ", " x0 "](" k ")" =>
  projected_subgradient_stepsize_average_iterate h_problem g t x0 k

end ProjectedSubgradientErgodicNotation

/-- Evaluating the stepsize-weighted average iterate at `k` gives the normalized weighted sum
`T_k⁻¹ • ∑_{n=0}^k t_n x^n`. -/
theorem projected_subgradient_stepsize_average_iterate_eq_sum
    (k : ℕ) :
    x^[h_problem, g, t, x0](k) = T[t](k)⁻¹ • Finset.sum (Finset.range (k + 1)) fun n ↦ t n • (
      projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
        h_problem.feasible_convex g t x0 n) := by
  rfl

-- Proof sketch: unfold `projected_subgradient_stepsize_average_iterate`; when `k = 0`, both
-- prefix sums have a single term indexed by `0`, so the weighted average is
-- `(t 0)⁻¹ • (t 0 • x^0)`. Cancel the nonzero scalar using `ht0`.
/-- If the initial stepsize is nonzero, the stepsize-weighted average iterate at `k = 0` is the
initial iterate `x^0`. -/
theorem projected_subgradient_stepsize_average_iterate_zero
    (ht0 : t 0 ≠ 0) :
    x^[h_problem, g, t, x0](0) = (
      projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
        h_problem.feasible_convex g t x0 0) := by
  -- The average at `k = 0` is the one-term normalized weighted sum.
  rw [projected_subgradient_stepsize_average_iterate_eq_sum]
  rw [projected_subgradient_stepsize_prefix_sum_zero]
  simp [ht0]

/-- The stepsize-weighted average is the finite center of mass of the ambient projected iterates,
with weights `t n` for indices zero through `k`. -/
lemma projected_subgradient_stepsize_average_iterate_eq_centerMass
    (k : ℕ) :
    x^[h_problem, g, t, x0](k) = (Finset.range (k + 1)).centerMass (fun n ↦ t n) (fun n ↦ (
      projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
        h_problem.feasible_convex g t x0 n)) := by
  -- This is just the owner definition of `Finset.centerMass`.
  simpa [Finset.centerMass, projected_subgradient_stepsize_prefix_sum] using
    projected_subgradient_stepsize_average_iterate_eq_sum
      (h_problem := h_problem) (g := g) (t := t) (x0 := x0) k

/-- If the stepsize prefix sums `T_k = ∑_{n=0}^k t_n` and `T_{k+1}` are nonzero, the next
weighted average is the previous average scaled by `T_k / T_{k+1}` plus the ambient projected
iterate at `k + 1` scaled by `t_{k+1} / T_{k+1}`. -/
theorem projected_subgradient_stepsize_average_iterate_succ
    (k : ℕ) (hTk : T[t](k) ≠ 0) (hTsucc : T[t](k + 1) ≠ 0) :
    x^[h_problem, g, t, x0](k + 1) =
      (T[t](k) / T[t](k + 1)) • x^[h_problem, g, t, x0](k) +
        (t (k + 1) / T[t](k + 1)) •
          projected_subgradient_method_iterate C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex g t x0 (k + 1) := by
  -- Rewrite both averages as center masses so the recursion becomes a one-point insertion.
  rw [projected_subgradient_stepsize_average_iterate_eq_centerMass
    (h_problem := h_problem) (g := g) (t := t) (x0 := x0) (k := k + 1)]
  rw [projected_subgradient_stepsize_average_iterate_eq_centerMass
    (h_problem := h_problem) (g := g) (t := t) (x0 := x0) (k := k)]
  -- Split `range (k + 2)` into the old prefix and the new index `k + 1`.
  simpa [projected_subgradient_stepsize_prefix_sum, Finset.sum_range_succ,
    Finset.range_add_one, add_comm, add_left_comm, add_assoc] using
    (Finset.centerMass_insert (i := k + 1) (t := Finset.range (k + 1))
      (w := fun n ↦ t n)
      (z := fun n ↦ projected_subgradient_method_iterate C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex g t x0 n)
      (by simp) (by simpa [projected_subgradient_stepsize_prefix_sum] using hTk))
