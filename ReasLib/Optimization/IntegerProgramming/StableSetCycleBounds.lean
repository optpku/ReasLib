/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Combinatorics.SimpleGraph.CyclicSupport
public import Mathlib.Basic.Real.Basic

/-!
# Bounds for stable sets on cyclic supports

This module defines the right-hand sides used in stable-set inequalities on
cyclic supports. The odd-cycle bound is `(n - 1) / 2` for a cycle of odd length
`n`. The web bound is `⌊n / (k + 1)⌋` for a web of length `n` and width `k`.
Both definitions use natural-number division before casting to `ℝ`.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 7.7.
-/

@[expose] public section

variable {V : Type}

/-- The odd-cycle inequality right-hand side attached to a cyclic support is `(length - 1) / 2`.
-/
def odd_cycle_inequality_rhs (C : CycleSupport V) : ℝ :=
  (((C.length - 1) / 2 : ℕ) : ℝ)

/-- `odd_cycle_inequality_rhs C` is the floor-half right-hand side `(|C| - 1) / 2`. -/
theorem odd_cycle_inequality_rhs_eq
    (C : CycleSupport V) :
    odd_cycle_inequality_rhs C = (((C.length - 1) / 2 : ℕ) : ℝ) := rfl

/-- The web inequality right-hand side is `⌊n / (k + 1)⌋`, implemented by natural-number
division. -/
def WebSupport.inequalityRhs (W : WebSupport V) : ℝ :=
  ((W.length / (W.width + 1) : ℕ) : ℝ)

/-- `WebSupport.inequalityRhs W` is the floor of `n / (k + 1)` for the web parameters of `W`. -/
theorem WebSupport.inequalityRhs_eq
    (W : WebSupport V) :
    WebSupport.inequalityRhs W = ((W.length / (W.width + 1) : ℕ) : ℝ) := rfl
