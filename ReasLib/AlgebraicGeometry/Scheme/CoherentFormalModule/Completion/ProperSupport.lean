/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.AdicCompletion.Basic
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Spec
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Module.Support.Proper

/-!
# Completion of coherent modules with proper support

This file restricts coherent completion to coherent modules with proper support and coherent
formal modules whose first stage has proper support.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}}

/-- The full category of coherent modules on `X` whose support is proper over `f : X ⟶ S`. -/
abbrev CoherentProperSupportOver (f : X ⟶ S) :=
  ObjectProperty.FullSubcategory
    ((fun ℱ : RingedSpace.Coh X.toRingedSpace ↦ HasProperSupportOver f ℱ.obj) :
      ObjectProperty (RingedSpace.Coh X.toRingedSpace))

/-- The stage indexed by `n` of a coherent formal module. -/
abbrev coherentFormalModuleStage
    {I : X.IdealSheafData} (M : Scheme.CoherentFormalModules X I) (n : ℕ) :
    RingedSpace.Coh X.toRingedSpace :=
  M.obj.obj (op n)

/-- The full category of coherent formal modules whose first stage has proper support over `f`. -/
abbrev CoherentFormalProperSupportOver (f : X ⟶ S) (I : X.IdealSheafData) :=
  ObjectProperty.FullSubcategory
    ((fun M : Scheme.CoherentFormalModules X I ↦
        HasProperSupportOver f (coherentFormalModuleStage M 1).obj) :
      ObjectProperty (Scheme.CoherentFormalModules X I))

end AlgebraicGeometry.Scheme.Modules
