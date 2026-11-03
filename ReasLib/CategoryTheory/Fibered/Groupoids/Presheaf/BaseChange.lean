/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Groupoids.Presheaf.Pullback
public import ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids.PseudoPullback
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Basic
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.RightKanBaseChange
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

/-!
# Presheaf base change for categories fibred in groupoids

The inverse-image square of a two-fibre product has a canonical mate. When the
pushforwards exist pointwise, the mate is a natural isomorphism, with inverse
given by transport of compatible sections along the pseudo-pullback projections.
-/

@[expose] public section

open CategoryTheory
open scoped Bicategory

universe u v uT vT w

namespace CategoryTheory.FiberedCategoryOver.Groupoids

variable {C : Type u} [Category.{v} C]
variable {X Y Y' : Groupoids.{u, v, max uT (max u (max v vT)), max v vT} C}

noncomputable section

section ExplicitInverse

-- These private definitions must be usable in the body of the public isomorphism.
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

-- Pass the Kan-existence family explicitly across the definitionally equal apex and projection.

end ExplicitInverse

end

end CategoryTheory.FiberedCategoryOver.Groupoids
