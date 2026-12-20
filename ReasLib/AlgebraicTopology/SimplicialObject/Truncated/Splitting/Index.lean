/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicTopology.SimplicialObject.Split
public import Mathlib.AlgebraicTopology.SimplexCategory.Truncated
import Mathlib.Tactic.CrossRefAttribute

/-!
# Indices for splittings of truncated simplicial objects

This leaf refines Mathlib's surjection indices by recording the bounded degree and the associated
morphism in the truncated simplex category.
-/

@[expose] public section

open CategoryTheory Opposite
open SimplexCategory SimplexCategory.Truncated SimplexCategory.Truncated.Hom
open scoped SimplexCategory.Truncated

namespace CategoryTheory.SimplicialObject.Truncated.Splitting

/-- The surjections indexing the canonical decomposition of a truncated simplex. -/
@[stacks 017P "truncated splitting index set"]
abbrev IndexSet {n : ℕ} (Δ : (SimplexCategory.Truncated n)ᵒᵖ) :=
  SimplicialObject.Splitting.IndexSet (op Δ.unop.obj)

namespace IndexSet

variable {n : ℕ} {Δ : (SimplexCategory.Truncated n)ᵒᵖ} (A : IndexSet Δ)

/-- The identity surjection as an index of the splitting decomposition at `Δ`. -/
@[stacks 017P "identity truncated splitting index"]
def id (Δ : (SimplexCategory.Truncated n)ᵒᵖ) : IndexSet Δ :=
  SimplicialObject.Splitting.IndexSet.id (op Δ.unop.obj)

end IndexSet

end CategoryTheory.SimplicialObject.Truncated.Splitting
