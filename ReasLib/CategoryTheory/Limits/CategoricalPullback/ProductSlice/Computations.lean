/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.ProductSlice.Basic
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.ProductSlice.Equivalence

@[expose] public section

/-!
# Product slices: computations

This module records the object, morphism, and unit/counit component formulas of the canonical
product-slice equivalence.  The deterministic functors live in `ProductSlice.Basic`, while the
equivalence owner lives in `ProductSlice.Equivalence`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.CategoricalPullback
open scoped CategoricalPullback

universe v u

namespace CategoryTheory

namespace Limits.CategoricalPullback.ProductSlice

section Computations

variable {C : Type u} [Category.{v} C] [HasBinaryProducts C]

/- Proof strategy: unfold only the public `toProduct` owner and read the domain of its `Over.mk` object. -/

/- Proof strategy: expose the product lift stored by `toProduct` and apply
`Limits.prod.lift_fst`. -/

/- Proof strategy: expose the product lift stored by `toProduct` and apply
`Limits.prod.lift_snd`. -/

/- Proof strategy: unfold the public functor owner and read the arrow supplied to `Over.homMk`. -/

/- Proof strategy: unfold only the public `fromProduct` owner and read its first object field. -/

/- Proof strategy: unfold only the public `fromProduct` owner and read its second object field. -/

/- Proof strategy: unfold the public inverse functor and read the identity isomorphism stored in
the categorical-pullback object. -/

/- Proof strategy: unfold the public inverse functor and read the identity isomorphism stored in
the categorical-pullback object. -/

/- Proof strategy: rewrite with `fromProduct.obj.iso` and read the inverse of the identity
isomorphism. -/

/- Proof strategy: unfold the public inverse functor and read the first `Over.homMk` component. -/

/- Proof strategy: unfold the public inverse functor and read the second `Over.homMk` component. -/

/- Proof strategy: unfold the public equivalence owner and read its forward-functor field. -/

/- Proof strategy: unfold the public equivalence owner and read its inverse-functor field. -/

end Computations

end Limits.CategoricalPullback.ProductSlice

end CategoryTheory
