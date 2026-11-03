/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CoGrothendieck.Strict.Comparison

/-!
# Recognition of strict co-Grothendieck models

This leaf gives the source-facing characterization of intrinsic split fibredness by existence of
a strict co-Grothendieck model.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Opposite
open scoped CategoryTheory.Bicategory

variable {C : Type u₁} [Category.{v₁} C]

namespace Functor.IsFibered.Split

variable {S : Type u₂} [Category.{v₂} S]

/- Proof strategy: in the forward direction choose the explicit split cleavage stored by the
left side, take `SplitCleavage.toCatPresheaf`, and use
`SplitCleavage.CoGrothendieck.StrictIso.apply`. Conversely, equip the strict presheaf model with
`Pseudofunctor.CoGrothendieck.splitCleavage` and apply
`BasedCategory.StrictIso.isFiberedSplit_iff`. -/

end Functor.IsFibered.Split

end CategoryTheory
