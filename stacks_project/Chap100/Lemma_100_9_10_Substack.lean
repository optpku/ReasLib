/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.EssentialImage
public import stacks_project.Chap94.Definition_94_12_1_AlgebraicStack
public import stacks_project.Chap100.Definition_100_9_1_Immersion

/-!
# Image of an immersion as a locally closed substack

A locally closed, open, or closed substack of an algebraic stack `X` is an algebraic
stack `Y` equipped with a strictly full immersion `ι : Y ⟶ X`. The essential image of
an immersion is the canonical such subcategory, recovered as `objectProperty`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open AlgebraicGeometry.Groupoids.Hom
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.Groupoids.Hom

variable {S : Scheme.{u}}

/-- A 1-morphism of categories fibred in groupoids presents a strictly full
subcategory of the target when its underlying total functor is fully faithful. -/
class IsStrictlyFull {X Y : GroupoidsOver S} (f : X ⟶ Y) : Prop where
  /-- The underlying total functor is full. -/
  full : (toFunctor f).Full
  /-- The underlying total functor is faithful. -/
  faithful : (toFunctor f).Faithful

namespace IsStrictlyFull

end IsStrictlyFull

end AlgebraicGeometry.Groupoids.Hom

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

namespace LocallyClosedSubstack

variable {X : GroupoidsOver S} 

/-- The essential image of a 1-morphism of categories fibred in groupoids, as a
replete full subcategory of the target total category. -/
abbrev imageObjects {Z : GroupoidsOver S} (i : Z ⟶ X) : ObjectProperty X.total :=
  (toFunctor i).essImage

end LocallyClosedSubstack

namespace OpenSubstack

variable {X : GroupoidsOver S} 

end OpenSubstack

namespace ClosedSubstack

variable {X : GroupoidsOver S} 

end ClosedSubstack

namespace LocallyClosedSubstack

variable {X : GroupoidsOver S} 

end LocallyClosedSubstack

end AlgebraicGeometry.AlgebraicStack
