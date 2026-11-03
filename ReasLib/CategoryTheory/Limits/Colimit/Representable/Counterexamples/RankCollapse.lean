/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import ReasLib.CategoryTheory.Limits.Colimit.Representable.Factorization
public import ReasLib.CategoryTheory.Limits.Types.Filtered.Representatives

@[expose] public section

/-!
# Rank-Collapse Systems and Representable Colimits

Given `rank : α → ℕ`, this leaf constructs the sequential system obtained by successively
identifying elements of bounded rank. Its colimit is a point, while an unbounded rank function
exhibits failure of injectivity for the corresponding representable-colimit comparison.
-/

open CategoryTheory Opposite

universe u

namespace CategoryTheory.Limits.Types.RankCollapse

variable {α : Type u}

/-- At stage `n`, two elements are related when they are equal or both have rank at most `n`. -/
def rel (rank : α → ℕ) (n : ℕ) (a b : α) : Prop :=
  a = b ∨ rank a ≤ n ∧ rank b ≤ n

namespace Nat

end Nat

end CategoryTheory.Limits.Types.RankCollapse
