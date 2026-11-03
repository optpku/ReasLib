/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Pith.Biterminal
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Bilimit
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Pith
import Mathlib.Tactic.CrossRefAttribute

/-!
# Universal property of the explicit categorical pullback

The canonical categorical-pullback square is a bilimit in `Cat` and hence biterminal after
passing to the locally groupoidal pith.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Limits

open Bicategory
open CategoricalPullback
open scoped Bicategory CategoricalPullback

variable {A : Type (max u v)} [Category.{v} A]
variable {B : Type (max u v)} [Category.{v} B]
variable {C : Type (max u v)} [Category.{v} C]
variable (F : A ⥤ C) (G : B ⥤ C)

namespace CategoricalPullback.catCommSqOver

/- Proof strategy: for every categorical square `S`, use `functorEquiv F G S.pt`. Its inverse
constructs the comparison functor to `F ⊡ G`, while full faithfulness gives the unique compatible
natural transformation between any two lifts. Translate this equivalence through
`CatCommSqOver.toPseudoPullbackCone` and construct the generic
`ColaxCostructuredArrow.IsUniversal` property. -/

/- Proof strategy: `catCommSqOver.isBilimit F G` supplies the full `Cat`-bilimit property, and
`PseudoPullbackCone.toPith.isBiterminal` applies through `CatCommSqOver.toPith`. -/

end CategoricalPullback.catCommSqOver

end CategoryTheory.Limits
