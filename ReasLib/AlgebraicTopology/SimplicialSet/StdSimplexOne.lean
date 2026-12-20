/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplexOne
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.AlgebraicTopology.SimplexCategory.ToMkOne

/-!
# The standard simplicial one-simplex

Small computational support for the canonical enumeration of the simplices of `Δ[1]`.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

universe u v

namespace SSet.stdSimplex

/-- The canonical equivalence between `Fin (n + 2)` and the `n`-simplices of `Δ[1]`. -/
@[stacks 019L "simplices of the simplicial interval"]
noncomputable def objMk₁Equiv (n : ℕ) :
    Fin (n + 2) ≃ (Δ[1] : SSet.{u}).obj (op ⦋n⦌) :=
  (SimplexCategory.toMk₁Equiv (n := n)).trans
    (objEquiv.{u} (n := ⦋1⦌) (m := op ⦋n⦌)).symm

/-- Eliminate an `n`-simplex of `Δ[1]` into its zero endpoint, one endpoint, or one of the
`n` interior cut positions. -/
@[stacks 019L "three-way elimination for simplices of the simplicial interval"]
noncomputable def objMk₁Cases {n : ℕ} {α : Sort v}
    (zero one : α) (interior : Fin n → α)
    (x : (Δ[1] : SSet.{u}).obj (op ⦋n⦌)) : α :=
  Fin.lastCases zero (Fin.cases one interior) ((objMk₁Equiv n).symm x)

end SSet.stdSimplex
