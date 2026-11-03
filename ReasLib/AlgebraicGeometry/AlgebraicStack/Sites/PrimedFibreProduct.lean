/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import ReasLib.CategoryTheory.Fibered.Groupoids.YonedaPushforward
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.Morphism

/-!
# Primed Yoneda 2-fibre products

For a 1-morphism `f : X ⟶ Y` of algebraic stacks and a lisse (resp. flat) object
`y` of `Y`, the primed 2-fibre product `(V ×_{y,Y} X)'` is the full subcategory
of `yonedaFibreProduct f ⟨y.obj, rfl⟩` on objects whose projection to `X` is
lisse (resp. flat). The restricted projection `pr'` lands in the lisse-étale
(resp. flat-fppf) site of `X`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.ObjectProperty
open FiberedCategoryOver.Groupoids Limits Opposite
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}

end AlgebraicGeometry.AlgebraicStack
