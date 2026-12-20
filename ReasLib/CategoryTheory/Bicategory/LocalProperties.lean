/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.CategoryTheory.Bicategory.LocallyGroupoid
public import Mathlib.CategoryTheory.Equivalence

/-!
# Local properties of pseudofunctors

A pseudofunctor induces a functor on each hom category. The objects of a hom category
are the 1-morphisms between a fixed pair of objects, and its arrows are the 2-morphisms
between those 1-morphisms.

A pseudofunctor is locally fully faithful when each of these functors induces bijections
on sets of 2-morphisms between fixed 1-morphisms. It is locally an equivalence when each
hom functor is an equivalence of categories. This additionally requires each 1-morphism
between the images of the two objects to be isomorphic, by an invertible 2-morphism, to
the image of a 1-morphism in the source hom category.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory
open ObjectProperty
open scoped Bicategory

universe w v u

namespace Pseudofunctor

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
variable {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- A pseudofunctor is locally fully faithful when each induced functor on a hom category is
fully faithful. This controls `2`-morphisms while retaining the actual source and target
`1`-morphisms. -/
@[stacks 0040 "locally fully faithful pseudofunctor"]
class IsLocallyFullyFaithful (F : B ⥤ᵖ C) : Prop where
  /-- Every functor induced on a hom category is full. -/
  mapFunctor_full (X Y : B) : (F.mapFunctor X Y).Full
  /-- Every functor induced on a hom category is faithful. -/
  mapFunctor_faithful (X Y : B) : (F.mapFunctor X Y).Faithful

attribute [instance] IsLocallyFullyFaithful.mapFunctor_full
  IsLocallyFullyFaithful.mapFunctor_faithful

/-- A pseudofunctor is locally an equivalence when it induces an equivalence on every hom category.
This name distinguishes equivalence on hom categories from `IsLocallyFullyFaithful`, which only
records fullness and faithfulness on `2`-morphisms. -/
@[stacks 0040 "pseudofunctor inducing equivalences on hom categories"]
class IsLocallyEquivalence (F : B ⥤ᵖ C) : Prop where
  /-- Every functor induced on a hom category is an equivalence. -/
  mapFunctor_isEquivalence (X Y : B) : (F.mapFunctor X Y).IsEquivalence

attribute [instance] IsLocallyEquivalence.mapFunctor_isEquivalence

/- Proof strategy: for each hom functor, obtain `Full` and `Faithful` from its
`IsEquivalence` instance. -/

/- Proof strategy: every induced Hom functor is the identity functor, hence an equivalence. -/

universe w₃ v₃ u₃

variable {D : Type u₃} [Bicategory.{w₃, v₃} D]

/- Proof strategy: each induced Hom functor is the composite of the two induced Hom functors;
fullness and faithfulness are closed under composition. -/

/- Proof strategy: each induced Hom functor is the composite of two equivalences of
categories, hence is an equivalence. -/

end Pseudofunctor

end CategoryTheory
