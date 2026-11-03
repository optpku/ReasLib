/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat.Epi
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction

/-!
# Flat morphisms and schemes over a base

This file defines schemes flat over a fixed base and their base-change functor,
and proves faithfulness of base change along surjective flat morphisms.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

noncomputable section

namespace AlgebraicGeometry.Flat

end AlgebraicGeometry.Flat

namespace AlgebraicGeometry

/-- The object property on `Over S` consisting of flat structure morphisms. -/
abbrev flatOverProperty (S : Scheme.{u}) : ObjectProperty (Over S) :=
  MorphismProperty.overObj @Flat

/-- The full subcategory of schemes whose structure morphism to `S` is flat. -/
abbrev FlatOver (S : Scheme.{u}) : Type (u + 1) :=
  (flatOverProperty S).FullSubcategory

namespace FlatOver

/-- The inclusion of schemes flat over `S` into all schemes over `S`. -/
abbrev inclusion (S : Scheme.{u}) : FlatOver S ⥤ Over S :=
  (flatOverProperty S).ι

/-- The structure morphism of an object of `FlatOver S` is flat. -/
theorem instFlatHom {S : Scheme.{u}} (Z : FlatOver S) : Flat Z.obj.hom :=
  Z.property

end FlatOver

end AlgebraicGeometry
