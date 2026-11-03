/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Cohomology.RHomExt

/-!
# The common proper stage of compact-support restriction duality

For a map of coherent ideal stages I' → I, ordinary restriction is
precomposition in RHom and compact restriction is tensoring that same map.
The horizontal arrows are the specified normalized proper pairings.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open RingedSpace.ModuleDerived.KFlat Scheme.Hom DerivedCategory.TStructure
open Scheme.DerivedQCoh.ProperDualizingComplex

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived.Cohomology

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsLocallyNoetherian X]

variable {I I' : Scheme.DerivedQCoh X} (a : I' ⟶ I) (M : Scheme.DerivedQCoh X)
variable (hI : DerivedCategory.cohomologyIn (SheafOfModules.isCoherent X.ringCatSheaf) I.obj)
variable (hIa : (t.minus : ObjectProperty (RingedSpace.ModuleDerived X.toRingedSpace)) I.obj)
variable (hI' : DerivedCategory.cohomologyIn (SheafOfModules.isCoherent X.ringCatSheaf) I'.obj)
variable (hI'a : (t.minus : ObjectProperty (RingedSpace.ModuleDerived X.toRingedSpace)) I'.obj)
variable (hM : DerivedCategory.cohomologyIn (SheafOfModules.isCoherent X.ringCatSheaf) M.obj)
variable (hMb : (t.plus : ObjectProperty (RingedSpace.ModuleDerived X.toRingedSpace)) M.obj)

end AlgebraicGeometry.Scheme.ModuleDerived.Cohomology
