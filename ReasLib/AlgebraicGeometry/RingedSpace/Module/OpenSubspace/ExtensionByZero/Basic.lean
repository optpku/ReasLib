/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.OpenSubsetExtensionByInitial
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.OpenSubset
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous.Restrict
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace.Restriction
public import ReasLib.Topology.Sheaves.Ring.Pullback
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Extension by zero for modules on open subspaces

This file owns the underived lower-shriek functor for an open subspace of a ringed space.  It
separates the generic module-sheaf extension-by-zero construction from the change-of-rings
comparison which identifies the restricted ringed-space structure sheaf with the ambient pullback.
-/

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

/-- The category of module sheaves over the pullback of `X`'s ring sheaf to the open subspace
`U`.  This is the ambient-pullback model for modules on `X|_U`. -/
abbrev pullbackModuleCategory
    (X : RingedSpace.{u}) (U : Opens X.carrier) :=
  SheafOfModules
    ((TopCat.Sheaf.pullback RingCat U.inclusion').obj (RingedSpace.ringCatSheaf X))

local instance (X : RingedSpace.{u}) (U : Opens X.carrier) :
    Category.{u} (pullbackModuleCategory.{u, u} X U) :=
  SheafOfModules.instCategory
    (R := (TopCat.Sheaf.pullback RingCat U.inclusion').obj (RingedSpace.ringCatSheaf X))

/-- The canonical identification of the structure ring sheaf on `X|_U` with the pullback of the
structure ring sheaf on `X`. -/
noncomputable abbrev openSubspaceRingSheafIso
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})] :
    RingedSpace.ringCatSheaf (X.restrict U.isOpenEmbedding) ≅
      (TopCat.Sheaf.pullback RingCat U.inclusion').obj (RingedSpace.ringCatSheaf X) := by
  let eComm :
      (X.restrict U.isOpenEmbedding).sheaf ≅
        (TopCat.Sheaf.pullback CommRingCat U.inclusion').obj X.sheaf :=
    (U.isOpenEmbedding.sheafPullbackIso CommRingCat).symm.app X.sheaf
  -- Defeq pin between the opens-site presentation of `X.restrict U` and `TopCat.of U`.
  let _ :
      (Opens.grothendieckTopology
        ↑((Opens.toTopCat ↑X.toPresheafedSpace).obj U)).PreservesSheafification
        (forget₂ CommRingCat RingCat.{u}) := by
    change (Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})
    infer_instance
  change
    (sheafCompose (Opens.grothendieckTopology (TopCat.of U))
      (forget₂ CommRingCat RingCat)).obj
        ((X.restrict U.isOpenEmbedding).sheaf) ≅
      (TopCat.Sheaf.pullback RingCat U.inclusion').obj (RingedSpace.ringCatSheaf X)
  exact
    (sheafCompose (Opens.grothendieckTopology (TopCat.of U))
      (forget₂ CommRingCat RingCat)).mapIso eComm ≪≫
      TopCat.Sheaf.ringSheafOfCommPullbackIso U.inclusion' X.sheaf

/-- The change-of-rings bridge from intrinsic `𝒪_U`-modules to modules over the pullback model
of the ambient structure sheaf. -/
noncomputable abbrev OpenSubspace.restrictionAlongRingSheafIso
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})] :
    openSubspaceModuleCategory X U ⥤ pullbackModuleCategory.{u, u} X U :=
  SheafOfModules.restrictScalars (openSubspaceRingSheafIso X U).inv

namespace OpenSubspace

/-- The canonical equivalence between intrinsic modules on `X|_U` and modules over the pullback
of the ambient structure sheaf to `U`. -/
noncomputable def moduleEquivalence
    (X : RingedSpace.{u}) (U : Opens X.carrier)
    [(Opens.grothendieckTopology (TopCat.of U)).PreservesSheafification
      (forget₂ CommRingCat RingCat.{u})] :
    openSubspaceModuleCategory X U ≌ pullbackModuleCategory.{u, u} X U :=
  SheafOfModules.Restriction.equivalenceOfIso (openSubspaceRingSheafIso X U)

end OpenSubspace

namespace OpenSubspace.ExtensionByZero

end OpenSubspace.ExtensionByZero

end AlgebraicGeometry.RingedSpace
