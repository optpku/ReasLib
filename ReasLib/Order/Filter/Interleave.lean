/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Eventual properties of interleaved sequences

A predicate on the natural numbers holds eventually if it holds eventually along both
the even and odd subsequences. A single threshold can be chosen beyond the thresholds
from both subsequences.
-/

public section

open Filter

/-- An eventual property of both the even and odd subsequences is eventual for the
whole sequence. -/
theorem eventually_atTop_of_even_odd {p : ℕ → Prop}
    (heven : ∀ᶠ n in atTop, p (2 * n))
    (hodd : ∀ᶠ n in atTop, p (2 * n + 1)) :
    ∀ᶠ n in atTop, p n := by
  obtain ⟨Neven, hNeven⟩ := eventually_atTop.mp heven
  obtain ⟨Nodd, hNodd⟩ := eventually_atTop.mp hodd
  apply eventually_atTop.mpr
  refine ⟨2 * max Neven Nodd + 1, ?_⟩
  intro n hn
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · apply hNeven k
    have hdouble : 2 * max Neven Nodd ≤ 2 * k :=
      (Nat.le_succ (2 * max Neven Nodd)).trans hn
    exact (Nat.le_max_left Neven Nodd).trans
      (Nat.le_of_mul_le_mul_left hdouble Nat.two_pos)
  · apply hNodd k
    have hdouble : 2 * max Neven Nodd ≤ 2 * k :=
      Nat.add_le_add_iff_right.mp hn
    exact (Nat.le_max_right Neven Nodd).trans
      (Nat.le_of_mul_le_mul_left hdouble Nat.two_pos)
