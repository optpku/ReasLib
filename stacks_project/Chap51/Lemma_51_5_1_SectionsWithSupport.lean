/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Module.SectionsWithSupport
public import ReasLib.Algebra.Category.ModuleCat.Support

@[expose] public section

universe u v w

namespace Module

variable {A : Type u} [CommRing A]
variable {M : Type v} [AddCommGroup M] [Module A M]

/- Compatibility checks for the promoted module-support API. -/
#check (Module.elementSupport :
  ∀ (A : Type u) [CommRing A] {M : Type v} [AddCommGroup M] [Module A M],
    M → Set (PrimeSpectrum A))

end Module

namespace CategoryTheory.ModuleCat

variable {A : Type u} [CommRing A]

/- Compatibility checks for the promoted categorical support API. -/
#check (CategoryTheory.ModuleCat.supportedOn :
  ∀ {A : Type u} [CommRing A] (T : Set (PrimeSpectrum A)),
    ObjectProperty (ModuleCat.{v} A))

end CategoryTheory.ModuleCat
