/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.CommRing
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Stalk
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor products and stalks of module presheaves

This file constructs the canonical tensor-stalk comparison for module presheaves directly from
the filtered-colimit presentation of a stalk.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Opposite TopologicalSpace

noncomputable section

universe u

namespace PresheafOfModules.Tensor.Stalk

variable {X : TopCat.{u}} {R : X.Presheaf CommRingCat.{u}}
variable (F G : PresheafOfModules
  (CategoryTheory.Presheaf.ringPresheafOfComm R)) (x : X)

/-- The stalk of the pointwise tensor product of two module presheaves. -/
abbrev source : ModuleCat (R.stalk x) :=
  PresheafOfModules.stalkModuleCatOfCommRing
    (PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := R) F G) x

/-- The tensor product over the stalk ring of the two module-presheaf stalks. -/
abbrev target : ModuleCat (R.stalk x) :=
  PresheafOfModules.stalkModuleCatOfCommRing F x ⊗
    PresheafOfModules.stalkModuleCatOfCommRing G x

/-- The pure tensor of the germs of two sections over a common neighborhood. -/
def germTensor (U : Opens X) (hx : x ∈ U)
    (m : F.obj (op U)) (n : G.obj (op U)) : target F G x :=
  TopCat.Presheaf.germ F.presheaf U x hx m ⊗ₜ[R.stalk x]
    TopCat.Presheaf.germ G.presheaf U x hx n

/-- A neighborhood section presenting an element of a module-presheaf stalk. -/
structure Representative
    (H : PresheafOfModules (ringPresheaf R))
    (x : X) where
  /-- The neighborhood on which the representative is defined. -/
  neighborhood : Opens X
  /-- The base point belongs to the representative neighborhood. -/
  memNeighborhood : x ∈ neighborhood
  /-- The section whose germ represents the stalk element. -/
  value : H.obj (op neighborhood)

/-- A chosen neighborhood representative of a module-presheaf stalk element. Its mathematical
content is exposed by `representative_germ`; downstream constructions should use that theorem. -/
noncomputable def representative
    (H : PresheafOfModules (ringPresheaf R))
    (m : PresheafOfModules.stalkModuleCatOfCommRing H x) : Representative H x :=
  let h := TopCat.Presheaf.exists_germ_eq H.presheaf m
  { neighborhood := h.choose
    memNeighborhood := h.choose_spec.choose
    value := h.choose_spec.choose_spec.choose }

/-- The common neighborhood used to tensor two chosen stalk representatives. -/
noncomputable def commonOpen
    (m : PresheafOfModules.stalkModuleCatOfCommRing F x)
    (n : PresheafOfModules.stalkModuleCatOfCommRing G x) : Opens X :=
  (representative x F m).neighborhood ⊓ (representative x G n).neighborhood

end PresheafOfModules.Tensor.Stalk
