/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.ComposableArrows.ZeroPrecomp.Map
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Functorial Zero Precomposition

Adjoining a fixed number of zero morphisms is a functor on finite composable
rows.  This packages the object and morphism APIs from `ZeroPrecomp` and
`ZeroPrecomp.Map` for direct use in downstream constructions.
-/

open CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.ComposableArrows

variable {D : Type u} [Category.{v} D] [HasZeroMorphisms D] [HasZeroObject D]

namespace zeroPrecomp

end zeroPrecomp

end CategoryTheory.ComposableArrows
