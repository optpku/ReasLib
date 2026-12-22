/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Left
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Right
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Functor.Left
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Functor.Right
public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Denominator
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Naturality.Left
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Naturality.Right
public import Mathlib.CategoryTheory.ObjectProperty.InheritedFromHom
public import ReasLib.CategoryTheory.ObjectProperty.Localization.FullSubcategory
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Domains of Definition for Pointwise Derived Functors

For an arbitrary morphism property, pointwise left and right derived functors need only be
defined on an object property of the source category.  This leaf owns those object properties,
their full subcategories, and the restriction of the localization class.  It deliberately has no
triangulated-category hypotheses.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open MorphismProperty ObjectProperty

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  (F : D ⥤ D') (S : MorphismProperty D)

namespace Functor.RightDerived.Definedness

/-- the object property of points at which the pointwise right-derived value of
`F` with respect to `S` is defined. -/
@[stacks 05SU]
abbrev property : ObjectProperty D :=
  fun X ↦ F.HasPointwiseRightDerivedFunctorAt S X

/-- the full subcategory on which the pointwise right-derived value of `F` is
defined. -/
@[stacks 05SE]
abbrev Domain := (property F S).FullSubcategory

/-- the localization class obtained by restricting `S` to the right-derived
defined full subcategory. -/
@[stacks 05SE]
abbrev system : MorphismProperty (Domain F S) :=
  fullSubcategoryLocalizationSystem (property F S) S

/-- an object in the right-derived-defined full subcategory supplies the corresponding
pointwise definedness fact to ambient typeclass search. -/
@[stacks 05SE]
instance Domain.hasPointwise (X : Domain F S) :
    F.HasPointwiseRightDerivedFunctorAt S X.obj :=
  X.property

end Functor.RightDerived.Definedness

namespace Functor.LeftDerived.Definedness

/-- the object property of points at which the pointwise left-derived value of
`F` with respect to `S` is defined. -/
@[stacks 05SU]
abbrev property : ObjectProperty D :=
  fun X ↦ F.HasPointwiseLeftDerivedFunctorAt S X

/-- the full subcategory on which the pointwise left-derived value of `F` is
defined. -/
@[stacks 05SE]
abbrev Domain := (property F S).FullSubcategory

/-- the localization class obtained by restricting `S` to the left-derived
defined full subcategory. -/
@[stacks 05SE]
abbrev system : MorphismProperty (Domain F S) :=
  fullSubcategoryLocalizationSystem (property F S) S

/-- an object in the left-derived-defined full subcategory supplies the corresponding
pointwise definedness fact to ambient typeclass search. -/
@[stacks 05SE]
instance Domain.hasPointwise (X : Domain F S) :
    F.HasPointwiseLeftDerivedFunctorAt S X.obj :=
  X.property

end Functor.LeftDerived.Definedness

end CategoryTheory
