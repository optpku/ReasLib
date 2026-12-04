/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Fundamental
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Graph

/-!
# Graphs and fundamental cycles

This module re-exports the theory of fundamental cycles on locally
Noetherian schemes, with generic multiplicities given by lengths of local
rings. It also exports the graph construction for a morphism `f` from `Y`
to `X` over a field `k`, given by `(f, id)` into `X ×ₖ Y`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicCycle

end AlgebraicGeometry.AlgebraicCycle
