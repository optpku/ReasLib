/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.SupportedOn.Derived
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Flat
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Composition
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.RingTheory.KrullDimension.Basic

/-!
# Inverse images of supports under base change

For a ring homomorphism `f : A →+* B`, `inverseImageSupport f T` consists of the
prime ideals of `B` whose contractions to `A` belong to `T`. This is the pullback
of the prescribed support along the induced map of prime spectra.
-/

@[expose] public section

open CategoryTheory
open ObjectProperty.FullSubcategory
open ModuleCat.DerivedExtension.Flat

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.SupportedOn

variable {A B : Type u} [CommRing A] [CommRing B]

/-- The inverse image in `PrimeSpectrum B` of a support `T` along `f : A →+* B`. -/
abbrev inverseImageSupport (f : A →+* B) (T : Set (PrimeSpectrum A)) :
    Set (PrimeSpectrum B) :=
  PrimeSpectrum.comap f ⁻¹' T

end CategoryTheory.ModuleCat.SupportedOn
