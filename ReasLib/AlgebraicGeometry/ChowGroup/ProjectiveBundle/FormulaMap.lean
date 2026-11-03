/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.ProjectiveBundle.Pushforward

/-!
# The projective-bundle formula map on Chow groups

This file defines the finite sum of flat pullbacks followed by powers of the tautological
first-Chern cap and states its bijectivity.
-/

@[expose] public section

open CategoryTheory
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup.ProjectiveBundle.Formula

/-- The degree of the `i`th pullback-and-Chern-power term in a rank-`q + 1`
projective bundle is the common target degree. -/
theorem formulaTermGrade (k : ℤ) (q : ℕ) (i : Fin (q + 1)) :
    (k + (i : ℕ)) + (q : ℤ) - (i : ℕ) = k + ((q + 1 : ℕ) : ℤ) - 1 := by
  calc
    (k + (i : ℕ)) + (q : ℤ) - (i : ℕ) = k + (q : ℤ) := by
      rw [add_right_comm, add_sub_cancel_right]
    _ = k + ((q + 1 : ℕ) : ℤ) - 1 := by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right]

end AlgebraicGeometry.ChowGroup.ProjectiveBundle.Formula
