/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.ProductSlice.Basic

@[expose] public section

/-!
# Product slices: equivalence

This module owns the unit, counit, and triangle data for the canonical equivalence between the
categorical pullback of slice projections and the slice over a product.  Component formulas are
kept in `ProductSlice.Computations`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.CategoricalPullback
open scoped CategoricalPullback

universe v u

namespace CategoryTheory

namespace Limits.CategoricalPullback.ProductSlice

section Equivalence

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

variable {C : Type u} [Category.{v} C] [HasBinaryProducts C]

namespace Implementation

/- Proof strategy: unfold the two functors and use `Limits.prod.lift_fst`. -/

/- Proof strategy: unfold the two functors, use `Limits.prod.lift_snd`, and cancel
`x.iso.inv ≫ x.iso.hom`. -/

/- Proof strategy: unfold the component isomorphisms; both sides reduce to the identity on
`x.fst.left` using the inverse-hom identity of `x.iso`. -/

/- Proof strategy: apply `CategoricalPullback.hom_ext` and then `Over.OverMorphism.ext`; the first
projection is immediate and the second is `CategoricalPullback.Hom.w' f`. -/

/- Proof strategy: unfold both functors and use the product extensionality identity
`Limits.prod.lift (c.hom ≫ fst) (c.hom ≫ snd) = c.hom`. -/

/- Proof strategy: apply `Over.OverMorphism.ext`; both sides have underlying morphism `g.left`. -/

/- Proof strategy: apply `Over.OverMorphism.ext`; the underlying morphism is the identity. -/

end Implementation

/- The canonical equivalence is assembled from the two explicit functors and the single unit,
   counit, and triangle package above. -/

end Equivalence

end Limits.CategoricalPullback.ProductSlice

end CategoryTheory
