/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.LeftDerived.Composition
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived.Composition

@[expose] public section

/-!
# Composition of derived extension of scalars

@stack 064M

This specializes the generic composition isomorphism for total left derived functors to module
extension of scalars.  It is the canonical comparison between iterated and direct derived scalar
extension.
-/

open CategoryTheory
open ComplexShape

noncomputable section

universe u v

namespace CategoryTheory.ModuleCat.DerivedExtension.Composition

section

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]

/-- The homotopy-to-derived functor for extension along `τ.comp σ` is canonically identified
with the composite model used for iterated derived extension. -/
noncomputable abbrev toDerivedIso (σ : R →+* A) (τ : A →+* B) :
    ModuleCat.extendScalarsToDerived.{u, u, max u v} (τ.comp σ) ≅
      (ModuleCat.extendScalars.{u, u, max u v} σ).mapHomotopyCategory (up ℤ) ⋙
        ModuleCat.extendScalarsToDerived.{u, u, max u v} τ :=
  Functor.LeftDerived.Homotopy.Composition.toDerivedIso
    (ModuleCat.extendScalars.{u, u, max u v} τ)
    (ModuleCat.extendScalars.{u, u, max u v} σ)
    (ModuleCat.extendScalars.{u, u, max u v} (τ.comp σ))
    (ModuleCat.extendScalarsComp.{u, v} σ τ)

end

end CategoryTheory.ModuleCat.DerivedExtension.Composition

namespace CategoryTheory.ModuleCat

section

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]

end

end CategoryTheory.ModuleCat
