/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.OverSections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.LocalSectionMul
import Mathlib.Tactic.CrossRefAttribute

/-!
# Endomorphisms of the structure module on a slice

Every endomorphism of the restricted structure module is multiplication by a unique local
section.  The inverse map is explicit: view the endomorphism as a section of the structure module
and evaluate that section at the terminal object of the slice.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable (O : Sheaf J CommRingCat.{w})

/-- Recover the local section defining an endomorphism of the restricted structure module. -/
@[stacks 03EM "local section from a structure-module endomorphism"]
noncomputable def sectionActionUnitInv (U : C)
    (f : End ((unitModule J O).over U)) : O.obj.obj (op U) :=
  sectionsOverEquiv (unitModule J O) U
    (((unitModule J O).over U).unitHomEquiv f)

end SheafOfModules.RingedSite
