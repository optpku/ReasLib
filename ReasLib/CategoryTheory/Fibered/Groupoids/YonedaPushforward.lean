/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import ReasLib.CategoryTheory.Fibered.Groupoids.SliceBaseChange
public import ReasLib.CategoryTheory.Fibered.YonedaEvaluation.Groupoids
public import ReasLib.CategoryTheory.Presheaf.Basic

/-!
# Yoneda pushforward for categories fibred in groupoids

This module re-exports slice base change and Yoneda evaluation for categories fibred in
groupoids, together with schemes, presheaves, limits of types, and Kan extension adjunctions.
For a morphism of categories fibred in groupoids over the slice category of a scheme, the
pushforward setup assumes that every presheaf on the source total category admits a right Kan
extension along the opposite of the induced functor on total categories.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor Limits Opposite FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u w

namespace CategoryTheory.FiberedCategoryOver.Groupoids

variable {S : Scheme.{u}}
variable {X Y : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u} (Over S)}

namespace yonedaFibreProduct

end yonedaFibreProduct

variable (f : X ⟶ Y)
variable [∀ P : Presheaf X.total, (toFunctor f).op.HasRightKanExtension P]

end CategoryTheory.FiberedCategoryOver.Groupoids
