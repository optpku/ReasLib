/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.HomotopyEquiv
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 08Q3

# Contractibility of standard simplices

The standard simplex `Δ[m]` contracts to its last vertex. The degreewise formula, simplicial map,
directed homotopy, and resulting homotopy equivalence with `Δ[0]` are exposed separately.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory Opposite
open SSet (const ι₀ ι₁)
open SSet.stdSimplex (asOrderHom isTerminalObj₀ obj₀Equiv objMk)
open scoped Simplicial

noncomputable section

namespace SSet.stdSimplex

namespace contraction

end contraction

namespace homotopy

end homotopy

end SSet.stdSimplex
