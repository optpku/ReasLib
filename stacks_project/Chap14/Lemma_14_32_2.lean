/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialSet.Homotopy.Coskeletal
import StacksCheckRecall

/-!
@stack 01A9

# Lemma 14.32.2 compatibility facade

ReasLib owns both the directed simplicial-set homotopy produced by low-degree agreement with a
coskeletal target and its image in the reusable zigzag homotopy relation. The shared results do
not require the source to be coskeletal; this facade retains that source assumption while placing
the relation-valued textbook conclusion first.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.SimplicialObject
open scoped Simplicial

universe u

/- Lemma 14.32.2: if `f₀, f₁ : V ⟶ U` agree in degrees below `n`, and both `V` and `U`
are `n`-coskeletal, then `f₀` and `f₁` are homotopic. -/

/- The canonical owner proves the stronger directed simplicial-set homotopy without assuming
that the source is coskeletal. -/

