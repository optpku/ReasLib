/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An entry bound for a regularized residual model

Testing the model on damped solutions of the linearized equation gives a
one-parameter upper bound for the next scaled residual. This suffices to
count the steps until full steps give repeated squaring.
-/

public section

open Filter

namespace RegularizedResidual

variable {q : ℕ → ℝ}

/-- A damped trial gives a fixed decrease until the residual is small. -/
theorem decrease {r t : ℝ} (hr : 1 / 2 < r)
    (h : ∀ a ∈ Set.Icc (0 : ℝ) 1, t ≤ (1 - a) * r + a ^ 2 * r ^ 2) :
    t ≤ r - 1 / 4 := by
  have hp : 0 < r := by linarith
  refine (h (1 / (2 * r)) ⟨by positivity, (div_le_iff₀ (by positivity)).2 (by linarith)⟩).trans ?_
  apply le_of_eq
  field_simp
  ring

/-- The count includes the initial step used to bound the residual by
the squared initial distance. -/
theorem entry (hn : ∀ k, 0 ≤ q k)
    (h : ∀ k, ∀ a ∈ Set.Icc (0 : ℝ) 1,
      q (k + 1) ≤ (1 - a) * q k + a ^ 2 * q k ^ 2) :
    ∃ k : ℕ, (k : ℝ) ≤ 1 + 4 * q 1 ∧ q k ≤ 1 / 2 := by
  by_contra he
  have aux (n : ℕ) : (n : ℝ) + 4 * q (n + 1) ≤ 4 * q 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hl : 1 / 2 < q (n + 1) := by
        refine lt_of_not_ge fun hs => he ⟨n + 1, ?_, hs⟩
        push_cast
        linarith [hn (n + 1)]
      push_cast
      linarith [decrease hl (h (n + 1))]
  obtain ⟨n, hn'⟩ := exists_nat_gt (4 * q 1)
  linarith [aux n, hn (n + 1)]

/-- Full steps bound the tail by a geometric sequence. -/
theorem tendsto_zero (hn : ∀ k, 0 ≤ q k)
    (h : ∀ k, q (k + 1) ≤ q k ^ 2)
    {k : ℕ} (hk : q k ≤ 1 / 2) :
    Filter.Tendsto q Filter.atTop (nhds 0) := by
  have hb (j : ℕ) : q (j + k) ≤ 1 / 2 ∧ q (j + k) ≤ (1 / 2 : ℝ) ^ j := by
    induction j with
    | zero => simpa using And.intro hk (show q k ≤ 1 by linarith)
    | succ j ih =>
      rw [Nat.succ_add, pow_succ]
      have hh : q (j + k + 1) ≤ q (j + k) * (1 / 2) :=
        (h _).trans (by rw [sq]; exact mul_le_mul_of_nonneg_left ih.1 (hn _))
      exact ⟨by linarith [ih.1], hh.trans (mul_le_mul_of_nonneg_right ih.2 (by norm_num))⟩
  apply (tendsto_add_atTop_iff_nat k).mp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num))
    (fun j => hn (j + k)) (fun j => (hb j).2)

end RegularizedResidual
