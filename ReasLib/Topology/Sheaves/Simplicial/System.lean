/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.Topology.Sheaves.Functors
public import ReasLib.Topology.Sheaves.InverseLimit.Category
public import ReasLib.Topology.Sheaves.Simplicial.Site

/-!
# Sheaf systems on a simplicial space

The category of systems of sheaves on the stages of a simplicial space and its equivalence with
sheaves on the associated simplicial Zariski site.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace TopCat
open TopCat.Sheaf.InverseLimit
open TopCat.Presheaf.Pushforward renaming id → pushforwardId
open scoped Simplicial

noncomputable section

universe u v w

namespace CategoryTheory.SimplicialObject

variable (X : SimplicialObject TopCat.{u}) (C : Type (u + 1)) [Category.{u} C]

/-- The component of a system morphism on sections over an object of `zariskiSite X`. -/
def _root_.TopCat.Sheaf.InverseLimit.SheafSystem.Hom.appOpens
    {S T : SheafSystem (C := C) X} (α : SheafSystem.Hom S T) (U : zariskiSite X) :
    (S.stageSheaf U.base).presheaf.obj (op U.opens) ⟶
      (T.stageSheaf U.base).presheaf.obj (op U.opens) :=
  (α.app U.base).hom.app (op U.opens)

end CategoryTheory.SimplicialObject
