/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.Algebra.Category.ModuleCat.Pseudofunctor

/-!
# Descent for modules along a ring homomorphism

This file specializes the canonical descent-data functor of the extension-of-scalars
pseudofunctor to a single homomorphism of commutative rings.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace ModuleCat

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The singleton family in `CommRingCatᵒᵖ` associated to a ring homomorphism
`f : R →+* S`. -/
def descentFamily (f : R →+* S) :
    PUnit.{1} → (Opposite.op (CommRingCat.of S) ⟶ Opposite.op (CommRingCat.of R)) :=
  fun _ ↦ (CommRingCat.ofHom f).op

/-- The category of descent data for modules along `f : R →+* S`. -/
abbrev DescentData (f : R →+* S) :=
  Pseudofunctor.DescentData (C := CommRingCat.{u}ᵒᵖ) (ι := PUnit.{1})
    (S := Opposite.op (CommRingCat.of R))
    (X := fun _ ↦ Opposite.op (CommRingCat.of S))
    ((unopUnop CommRingCat.{u}).toPseudofunctor.comp
      CommRingCat.moduleCatExtendScalarsPseudofunctor) (descentFamily f)

/-- The canonical base-extension functor from `R`-modules to descent data along
`f : R →+* S`. -/
abbrev baseExtension (f : R →+* S) :
    ModuleCat.{u} R ⥤ DescentData f :=
  Pseudofunctor.toDescentData (C := CommRingCat.{u}ᵒᵖ)
    (ι := PUnit.{1}) (S := Opposite.op (CommRingCat.of R))
    (X := fun _ ↦ Opposite.op (CommRingCat.of S))
    ((unopUnop CommRingCat.{u}).toPseudofunctor.comp
      CommRingCat.moduleCatExtendScalarsPseudofunctor) (descentFamily f)

end ModuleCat

namespace RingHom

variable {R S : Type u} [CommRing R] [CommRing S]

/-- A ring homomorphism is a descent morphism for modules when its base-extension functor is
fully faithful. -/
abbrev DescentForModules (f : R →+* S) : Prop :=
  Nonempty (ModuleCat.baseExtension f).FullyFaithful

/-- A ring homomorphism is an effective descent morphism for modules when its base-extension
functor is an equivalence of categories. -/
abbrev EffectiveDescentForModules (f : R →+* S) : Prop :=
  (ModuleCat.baseExtension f).IsEquivalence

namespace EffectiveDescentForModules

end EffectiveDescentForModules

end RingHom
