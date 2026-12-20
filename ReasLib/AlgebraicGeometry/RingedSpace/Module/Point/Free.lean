/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Point
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TopSections
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import Mathlib.Tactic.CrossRefAttribute

/-!
# Free module sheaves on a ringed point

The equivalence between modules and module sheaves on a ringed point identifies the ordinary free
module on `I` with the free module sheaf on `I`. The two comparison morphisms are built from the
respective free universal properties.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedPoint.Module

variable (R : Type u) [CommRing R]

/-- The carrier of the inverse point-module functor is the carrier of the module on the top open.
This is an additive-carrier bridge for the scalar-transport equivalence. -/
noncomputable def topSectionsCarrierEquiv (G : (RingedPoint.of R).Modules) :
    ((equivalence R).inverse.obj G : Type u) ≃
      (G.val.obj (Opposite.op
        (⊤ : TopologicalSpace.Opens RingedPoint.carrier)) : Type u) :=
  Equiv.refl _

/-- The morphism from the point sheaf associated to the ordinary free module to the free module
sheaf, classified by the tautological free-sheaf sections. -/
noncomputable def pointFreeToFree (I : Type u) :
    (functor R).obj ((ModuleCat.free R).obj I) ⟶
      (SheafOfModules.free I : (RingedPoint.of R).Modules) :=
  ((equivalence R).toAdjunction.homEquiv ((ModuleCat.free R).obj I)
    (SheafOfModules.free I)).symm
      ((ModuleCat.freeHomEquiv (R := R) (X := I)
        (M := (equivalence R).inverse.obj (SheafOfModules.free I))).symm
          (↾(fun i ↦ (topSectionsCarrierEquiv R (SheafOfModules.free I)).symm
            (RingedSpace.sectionsEquivTop (SheafOfModules.free I)
              (SheafOfModules.freeSection i)))))

/-- The morphism from the free module sheaf to the point sheaf associated to the ordinary free
module, classified by the ordinary free basis on the top open. -/
noncomputable def freeToPointFree (I : Type u) :
    (SheafOfModules.free I : (RingedPoint.of R).Modules) ⟶
      (functor R).obj ((ModuleCat.free R).obj I) :=
  ((functor R).obj ((ModuleCat.free R).obj I)).freeHomEquiv.symm (fun i ↦
    RingedSpace.sectionFromTop ((functor R).obj ((ModuleCat.free R).obj I))
      ((topValueIso R ((ModuleCat.free R).obj I)).inv (ModuleCat.freeMk i)))

end AlgebraicGeometry.RingedPoint.Module
