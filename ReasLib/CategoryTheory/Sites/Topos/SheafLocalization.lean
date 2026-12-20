/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Adjunction.LeftExact
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.LocallyCartesianClosed.Sections

/-!
# Sheaf localization at an object

In a cartesian closed category with finite limits, taking the product with an object
defines a functor to the slice over that object, using the projection as the structure
map. Its right adjoint sends a slice object to its object of sections. The product
functor preserves finite limits, so these functors give a left-exact adjunction with
the slice as its source.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.LeftExactAdjunction

/-- The canonical left-exact adjunction from the slice over an object of a finite-limit
Cartesian closed category to the category itself has inverse image `Over.star object` and
direct image `Over.sections object`. -/
noncomputable def sheafLocalization
    {Base : Type u} [Category.{v} Base] [HasFiniteLimits Base]
    [CartesianMonoidalCategory Base] [MonoidalClosed Base] [BraidedCategory Base]
    (object : Base) [ChosenPullbacksAlong (curryRightUnitorHom object)] :
    LeftExactAdjunction (Over object) Base where
  inverseImageFunctor :=
    { obj := Over.star object
      property := (inferInstance : PreservesFiniteLimits (Over.star object)) }
  pushforward := Over.sections object
  adjunction := (Over.toOverSectionsAdj object).ofNatIsoLeft
    ((Over.forgetAdjStar object).rightAdjointUniq (forgetAdjToOver object)).symm

end CategoryTheory.LeftExactAdjunction
