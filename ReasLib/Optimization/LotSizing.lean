/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Defs

/-!
# Finite-horizon lot sizing

Inventory starts at a prescribed level and changes each period by
production minus demand. A binary setup variable activates an upper
bound on production, and end-of-period inventory must be nonnegative.

The objective sums setup, production, and inventory holding costs across
periods. The module also describes the set of costs attained by feasible
schedules.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014),
  Section 2.14.
-/

open scoped BigOperators

public section

namespace LotSizing

variable {n : ℕ}

/-- The lot-sizing feasibility constraints consist of the initial inventory equation, the period
balance equations, production activation bounds, nonnegative end-of-period inventories, and binary
setup variables. -/
def feasible
    (d M : Fin n → ℝ) (s0 : ℝ)
    (q : Fin n → ℝ) (stock : Fin (n + 1) → ℝ) (y : Fin n → ℝ) : Prop :=
  stock 0 = s0 ∧
    (∀ t : Fin n, stock t.succ = stock (Fin.castSucc t) + q t - d t) ∧
    (∀ t : Fin n, 0 ≤ q t ∧ q t ≤ M t * y t) ∧
    (∀ t : Fin n, 0 ≤ stock t.succ) ∧
    ∀ t : Fin n, y t = 0 ∨ y t = 1

/-- Membership in `feasible d M s0 q stock y` is exactly the conjunction of the lot-sizing
initial inventory, balance, production bound, nonnegative inventory, and binary setup
constraints. -/
theorem feasible_iff
    {d M : Fin n → ℝ} {s0 : ℝ}
    {q : Fin n → ℝ} {stock : Fin (n + 1) → ℝ} {y : Fin n → ℝ} :
    feasible d M s0 q stock y ↔
      stock 0 = s0 ∧
        (∀ t : Fin n, stock t.succ = stock (Fin.castSucc t) + q t - d t) ∧
        (∀ t : Fin n, 0 ≤ q t ∧ q t ≤ M t * y t) ∧
        (∀ t : Fin n, 0 ≤ stock t.succ) ∧
        ∀ t : Fin n, y t = 0 ∨ y t = 1 := by
  rfl

/-- The initial inventory equation extracted from feasibility. -/
theorem feasible_initial
    {d M : Fin n → ℝ} {s0 : ℝ}
    {q : Fin n → ℝ} {stock : Fin (n + 1) → ℝ} {y : Fin n → ℝ}
    (h_feasible : feasible d M s0 q stock y) : stock 0 = s0 := by
  rcases h_feasible with ⟨h_initial, _, _, _, _⟩
  exact h_initial

/-- The one-period balance equation extracted from feasibility. -/
theorem feasible_balance
    {d M : Fin n → ℝ} {s0 : ℝ}
    {q : Fin n → ℝ} {stock : Fin (n + 1) → ℝ} {y : Fin n → ℝ}
    (h_feasible : feasible d M s0 q stock y) (t : Fin n) :
    stock t.succ = stock (Fin.castSucc t) + q t - d t := by
  rcases h_feasible with ⟨_, h_balance, _, _, _⟩
  exact h_balance t

/-- The production lower and upper bounds extracted from feasibility. -/
theorem feasible_production_bounds
    {d M : Fin n → ℝ} {s0 : ℝ}
    {q : Fin n → ℝ} {stock : Fin (n + 1) → ℝ} {y : Fin n → ℝ}
    (h_feasible : feasible d M s0 q stock y) (t : Fin n) :
    0 ≤ q t ∧ q t ≤ M t * y t := by
  rcases h_feasible with ⟨_, _, h_bounds, _, _⟩
  exact h_bounds t

/-- The nonnegative end-of-period inventory condition extracted from feasibility. -/
theorem feasible_inventory_nonneg
    {d M : Fin n → ℝ} {s0 : ℝ}
    {q : Fin n → ℝ} {stock : Fin (n + 1) → ℝ} {y : Fin n → ℝ}
    (h_feasible : feasible d M s0 q stock y) (t : Fin n) :
    0 ≤ stock t.succ := by
  rcases h_feasible with ⟨_, _, _, h_nonneg, _⟩
  exact h_nonneg t

/-- The binary setup condition extracted from feasibility. -/
theorem feasible_setup_binary
    {d M : Fin n → ℝ} {s0 : ℝ}
    {q : Fin n → ℝ} {stock : Fin (n + 1) → ℝ} {y : Fin n → ℝ}
    (h_feasible : feasible d M s0 q stock y) (t : Fin n) :
    y t = 0 ∨ y t = 1 := by
  rcases h_feasible with ⟨_, _, _, _, h_binary⟩
  exact h_binary t

/-- The lot-sizing objective is the sum of setup, production, and holding costs over all periods. -/
def objective
    (f p i : Fin n → ℝ)
    (q : Fin n → ℝ) (stock : Fin (n + 1) → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ t : Fin n, (f t * y t + p t * q t + i t * stock t.succ)

/-- Unfolding equation for the lot-sizing objective. -/
theorem objective_def
    (f p i : Fin n → ℝ)
    (q : Fin n → ℝ) (stock : Fin (n + 1) → ℝ) (y : Fin n → ℝ) :
    objective f p i q stock y =
      ∑ t : Fin n, (f t * y t + p t * q t + i t * stock t.succ) := by
  rfl

/-- The set of objective values attained by feasible lot-sizing schedules. -/
def objectiveValues
    (d f p i M : Fin n → ℝ) (s0 : ℝ) : Set ℝ :=
  { r | ∃ q : Fin n → ℝ, ∃ stock : Fin (n + 1) → ℝ, ∃ y : Fin n → ℝ,
      feasible d M s0 q stock y ∧ objective f p i q stock y = r }

/-- Membership in the attained-value set means that some feasible schedule attains the value. -/
theorem mem_objectiveValues_iff
    {d f p i M : Fin n → ℝ} {s0 r : ℝ} :
    r ∈ objectiveValues d f p i M s0 ↔
      ∃ q : Fin n → ℝ, ∃ stock : Fin (n + 1) → ℝ, ∃ y : Fin n → ℝ,
        feasible d M s0 q stock y ∧ objective f p i q stock y = r := by
  rfl

end LotSizing
