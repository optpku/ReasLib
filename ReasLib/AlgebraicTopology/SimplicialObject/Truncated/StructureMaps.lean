/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Top structure maps of truncated simplicial objects

This file gives a truncated simplicial object the same concise face and degeneracy API as an
ordinary simplicial object.  The maps are taken in the top two degrees, which is the form used by
matching objects and one-step extensions.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial SimplexCategory.Truncated

universe u v

namespace CategoryTheory.SimplicialObject.Truncated

variable {C : Type u} [Category.{v} C]

/-- The `i`-th face from the top degree of a successor-truncated simplicial object. -/
@[stacks 0186 "top face of a truncated simplicial object",
  stacks 0188 "top face of a truncated simplicial object"]
def δ {n : ℕ} (U : SimplicialObject.Truncated C (n + 1)) (i : Fin (n + 2)) :
    U _⦋n + 1⦌ₙ₊₁ ⟶ U _⦋n⦌ₙ₊₁ :=
  U.map
    (SimplexCategory.Truncated.Hom.tr (SimplexCategory.δ i)
      (Nat.le_succ n) le_rfl).op

/-- The `i`-th degeneracy into the top degree of a successor-truncated simplicial object. -/
@[stacks 0186 "top degeneracy of a truncated simplicial object",
  stacks 0188 "top degeneracy of a truncated simplicial object"]
def σ {n : ℕ} (U : SimplicialObject.Truncated C (n + 1)) (i : Fin (n + 1)) :
    U _⦋n⦌ₙ₊₁ ⟶ U _⦋n + 1⦌ₙ₊₁ :=
  U.map
    (SimplexCategory.Truncated.Hom.tr (SimplexCategory.σ i)
      le_rfl (Nat.le_succ n)).op

end CategoryTheory.SimplicialObject.Truncated
