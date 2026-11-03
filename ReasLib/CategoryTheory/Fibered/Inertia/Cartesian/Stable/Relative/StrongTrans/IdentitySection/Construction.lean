/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Pseudofunctor.StrongTrans.LiftFrom.Construction
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Pseudofunctor.StrongTrans.LiftFrom.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Pseudofunctor.Relative.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Stable.Relative.Maps.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Pseudofunctor.Relative.ToBased.Construction
public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Stable relative-inertia identity-section transformation

The relative identity sections are assembled in three explicit layers.  We first construct the
based naturality isomorphism, then lift its target through the full subbicategory of fibred
objects, and finally restore the hom property for strongly cartesian arrows.  This keeps the
canonical pseudo-comma projection as the public source endpoint.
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

namespace identitySection

end identitySection

end FiberedCategoryOver.RelativeInertia.pseudoComma

end CategoryTheory
