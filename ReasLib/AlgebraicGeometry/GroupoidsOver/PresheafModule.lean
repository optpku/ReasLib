/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Bottom
public import ReasLib.AlgebraicGeometry.GroupoidsOver.StructureSheaf
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell
public import ReasLib.CategoryTheory.Sites.Chaotic
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.CategoryTheory.Sites.Topos.InternalModule

/-!
# Functoriality of presheaves of modules on categories fibred in groupoids

Inverse image is precomposition with canonical restriction of scalars. Direct image is
constructed on the bottom sites from the geometric direct image and the adjunct of the
structure-presheaf identification.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite
open FiberedCategoryOver.Groupoids

noncomputable section

universe u z

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

open CategoryTheory.Sheaf.InternalRing

variable {X Y : GroupoidsOver S} (f : X ⟶ Y)
variable [∀ P : X.totalᵒᵖ ⥤ Type u, (toFunctor f).op.HasPointwiseRightKanExtension P]

end AlgebraicGeometry.GroupoidsOver
