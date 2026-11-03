/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Pseudofunctor.StrongTrans.LiftTo.Construction
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Pseudofunctor.StrongTrans.LiftTo.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Pseudofunctor.Relative.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Stable.Relative.Maps.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Pseudofunctor.Relative.ToBased.Construction

/-!
# Stable relative-inertia forgetful transformation

The relative-inertia forgetful maps assemble into a strong transformation after fixing the
universe of the source fibred categories to `max w vS`.  The construction is layered through the
full subbicategory of fibred objects, so the canonical pseudo-comma projection remains the public
endpoint rather than an equality-transported wrapper.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

universe u v vS w

namespace CategoryTheory

open Bicategory ObjectProperty
open scoped Bicategory

namespace FiberedCategoryOver.RelativeInertia.pseudoComma

variable {C : Type u} [Category.{v} C]

namespace forget

end forget

end FiberedCategoryOver.RelativeInertia.pseudoComma

end CategoryTheory
