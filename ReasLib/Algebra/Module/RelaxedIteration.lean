/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel

/-!
# Relaxed fixed-point iteration

`relaxedOperatorIteration` starts at a prescribed point in a real module and
updates it by adding the current fixed-point residual `Tₙ xₙ - xₙ` scaled
by `λₙ`. Both the operator and the relaxation parameter may vary with the step.

The lemmas give the initial and successor values, express the successor as
the affine combination `(1 - λₙ) • xₙ + λₙ • Tₙ xₙ`, and identify the increment
with the scaled residual.
-/

public section

universe u

variable {H : Type u} [AddCommGroup H] [Module ℝ H]

/-- The relaxed fixed-point iteration attached to a family of operators `Tₙ`, relaxation
parameters `λₙ`, and an initial point `x₀`. -/
@[expose] def relaxedOperatorIteration (T : ℕ → H → H) (lam : ℕ → ℝ) (x0 : H) : ℕ → H
  | 0 => x0
  | n + 1 =>
      let xn := relaxedOperatorIteration T lam x0 n
      xn + lam n • (T n xn - xn)

/-- The relaxed iteration starts from the prescribed initial point `x₀`. -/
@[simp] theorem relaxedOperatorIteration_zero (T : ℕ → H → H) (lam : ℕ → ℝ) (x0 : H) :
    relaxedOperatorIteration T lam x0 0 = x0 := by
  -- Unfold the recursion at the initial index.
  rfl

/-- The relaxed iteration satisfies the defining recursion
`xₙ₊₁ = xₙ + λₙ • (Tₙ xₙ - xₙ)`. -/
@[simp] theorem relaxedOperatorIteration_succ (T : ℕ → H → H) (lam : ℕ → ℝ) (x0 : H) (n : ℕ) :
    relaxedOperatorIteration T lam x0 (n + 1) =
      let xn := relaxedOperatorIteration T lam x0 n
      xn + lam n • (T n xn - xn) := by
  -- Unfold the recursion at the successor index.
  rfl

/-- Each relaxed successor step is the affine combination `(1 - λₙ) • xₙ + λₙ • Tₙ xₙ`. -/
theorem RelaxedIteration.succ_eq_affineCombination
    (T : ℕ → H → H) (lam : ℕ → ℝ) (x0 : H) (n : ℕ) :
    relaxedOperatorIteration T lam x0 (n + 1) =
      (1 - lam n) • relaxedOperatorIteration T lam x0 n +
        lam n • T n (relaxedOperatorIteration T lam x0 n) := by
  -- Rewrite the recursion and collect the two `xₙ` contributions into `(1 - λₙ) • xₙ`.
  rw [relaxedOperatorIteration_succ]
  let xn := relaxedOperatorIteration T lam x0 n
  change xn + lam n • (T n xn - xn) = (1 - lam n) • xn + lam n • T n xn
  simp [sub_eq_add_neg, smul_add, add_smul, add_left_comm, add_comm]

/-- The increment of the relaxed iteration is the scaled residual `λₙ • (Tₙ xₙ - xₙ)`. -/
theorem RelaxedIteration.sub_eq_smul_residual
    (T : ℕ → H → H) (lam : ℕ → ℝ) (x0 : H) (n : ℕ) :
    relaxedOperatorIteration T lam x0 (n + 1) - relaxedOperatorIteration T lam x0 n =
      lam n •
        (T n (relaxedOperatorIteration T lam x0 n) - relaxedOperatorIteration T lam x0 n) := by
  -- Subtract the previous iterate from the recursive step.
  rw [relaxedOperatorIteration_succ]
  let xn := relaxedOperatorIteration T lam x0 n
  change xn + lam n • (T n xn - xn) - xn = lam n • (T n xn - xn)
  abel_nf
