/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.Combinatorics.Quiver.ReflQuiver

@[expose] public section

/-!
# Functorial Injectives

The primary data are an endofunctor and a natural monomorphism from the identity.  The associated
functor to the arrow category is derived API, so consumers do not have to transport along an
equality asserting that its source is the identity.
-/

namespace CategoryTheory

universe v u

/-- A category has functorial injective embeddings if it is equipped with an endofunctor `I`, a
natural transformation `𝟭 C ⟶ I` whose components are monomorphisms, and a choice of injective
object `I.obj A` for every `A`. -/
@[stacks 0139]
class HasFunctorialInjectives (C : Type u) [Category.{v} C] where
  /-- The functor of chosen injective targets. -/
  functor : C ⥤ C
  /-- The natural family of chosen injective embeddings. -/
  ι : 𝟭 C ⟶ functor
  /-- Each chosen embedding is a monomorphism. -/
  mono_app (A : C) : Mono (ι.app A)
  /-- Each chosen target is injective. -/
  injective_obj (A : C) : Injective (functor.obj A)

attribute [instance] HasFunctorialInjectives.mono_app
attribute [instance] HasFunctorialInjectives.injective_obj

namespace HasFunctorialInjectives

section

variable {C : Type u} [Category.{v} C] [HasFunctorialInjectives C]

/-- The chosen injective object associated to `A`. -/
@[stacks 0139 "chosen functorial injective target"]
abbrev obj (A : C) : C := functor.obj A

/-- The map between chosen injective targets induced by a morphism. -/
@[stacks 0139 "map between functorial injective targets"]
abbrev map {A B : C} (f : A ⟶ B) : obj A ⟶ obj B := functor.map f

/-- The canonical injective presentation determined by the chosen functorial injective embedding
of `A`. -/
@[stacks 0139 "canonical functorial injective presentation"]
def presentation (A : C) : InjectivePresentation A where
  J := obj A
  injective := injective_obj A
  f := HasFunctorialInjectives.ι.app A
  mono := mono_app A

end

section ArrowCompatibility

variable {C : Type u} [Category.{v} C]

end ArrowCompatibility

end HasFunctorialInjectives

/-- Functorial injective embeddings provide enough injectives. -/
instance {C : Type u} [Category.{v} C] [HasFunctorialInjectives C] :
    EnoughInjectives C where
  presentation A := ⟨HasFunctorialInjectives.presentation A⟩

end CategoryTheory
