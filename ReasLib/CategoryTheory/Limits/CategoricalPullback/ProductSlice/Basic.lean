/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison

@[expose] public section

/-!
# Product slices: basic constructions

This module owns the explicit functors between the categorical pullback of two slice
projections and the slice over the product.  The equivalence and its computation API are
layered in `ProductSlice.Equivalence` and `ProductSlice.Computations`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Limits.CategoricalPullback
open scoped CategoricalPullback

universe v u

namespace CategoryTheory

namespace Limits.CategoricalPullback.ProductSlice

section Basic

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

variable {C : Type u} [Category.{v} C] [HasBinaryProducts C]

namespace Implementation

/- The map compatibility equations are kept private because the public specification is the
   functor itself and its componentwise readouts in `ProductSlice.Computations`. -/

/- Proof strategy: use `Limits.prod.hom_ext`; the first projection is `Over.w f.fst`, while the
second combines `f.w` with `Over.w f.snd`. -/

end Implementation

namespace Implementation

/- Proof strategy: reassociate `Over.w g` and postcompose it with `Limits.prod.fst`. -/

/- Proof strategy: reassociate `Over.w g` and postcompose it with `Limits.prod.snd`. -/

/- Proof strategy: both sides reduce to `g.left` by the unit laws. -/

end Implementation

end Basic

end Limits.CategoricalPullback.ProductSlice

end CategoryTheory
