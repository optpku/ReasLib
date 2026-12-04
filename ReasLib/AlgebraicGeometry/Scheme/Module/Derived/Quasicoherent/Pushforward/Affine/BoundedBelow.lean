/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.PseudoCoherent.Finite
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.StructureSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.InternalHom.Coextension
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.RightAdjoint.BoundedBelow
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.ToUnbounded

/-!
# Bounded-below categories for affine pushforward

`PushforwardQCohPlus` is the bounded-below derived category of modules with
quasicoherent cohomology over the pushed-forward structure sheaf
`f_*𝒪_Y`. The functor `rightAdjointAmbient` restricts the input of a chosen
right adjoint to bounded-below complexes and regards its output as a
complex in the ambient derived category of modules on `Y`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.ObjectProperty
open DerivedCategory.TStructure
open DerivedCategory.Plus
open DerivedCategory.Plus.CohomologyIn
open AlgebraicGeometry
open RingedSpace.Hom RingedSpace.ModuleDerived
open RingedSpace.Hom.PushforwardStructure
open SheafOfModules.RingedSite.DerivedCoextension
open RingedSpace.ModuleDerived.KFlat
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DerivedQCoh

variable {X Y : Scheme.{u}}

/-- The bounded-below derived category of modules with quasi-coherent cohomology over the
pushed-forward structure sheaf `f_*𝒪_Y`. -/
abbrev PushforwardQCohPlus (f : Y ⟶ X) :=
  CohomologyIn
    (RingedSpace.quasiCoherentModuleProperty
      (target f.toShHom))

/-- The chosen right adjoint to derived pushforward, viewed as an ambient functor on
bounded-below objects. -/
noncomputable abbrev rightAdjointAmbient
    (a : DerivedQCoh X ⥤ DerivedQCoh Y) :
    Plus X ⥤ RingedSpace.ModuleDerived Y.toRingedSpace :=
  toUnbounded
      (RingedSpace.quasiCoherentModuleProperty X.toRingedSpace) ⋙ a ⋙
    (DerivedCategory.cohomologyIn
      (RingedSpace.quasiCoherentModuleProperty Y.toRingedSpace)).ι

end AlgebraicGeometry.Scheme.DerivedQCoh
