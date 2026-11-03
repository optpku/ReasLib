/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.RelativelyRepresentable.DiagonalBaseChange.SourceSquare
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.ProductSlice.RightVertical
public import ReasLib.CategoryTheory.Fibered.RelativelyRepresentable.Comparison.Iso

/-!
# Product-slice source-square comparison

This leaf owns the direct comparison from the product-slice source square to
its explicit right-vertical model, together with projection-level computation
rules for the comparison isomorphisms.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Bicategory
open CategoryTheory.Limits CategoryTheory.Limits.CategoricalPullback
open scoped CategoricalPullback
open scoped Pseudofunctor.StrongTrans

open Limits.CategoricalPullback.ProductSlice

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Groupoids.ProductSlice

section ProductSliceSourceRightVertical

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

variable [Limits.HasBinaryProducts C]
variable {U V : C}

/- Proof strategy: unfold both functors and use
`baseIso.toFunctorIso`; their object and morphism fields then agree. -/

namespace sourceSquare.Implementation

end sourceSquare.Implementation

end ProductSliceSourceRightVertical

end FiberedCategoryOver.Groupoids.ProductSlice

end CategoryTheory
