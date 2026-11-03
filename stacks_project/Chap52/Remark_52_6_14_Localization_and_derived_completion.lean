/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap52.Lemma_52_6_8
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Completion.Localization
import StacksCheckRecall

public section

open CategoryTheory CategoryTheory.Limits
open SheafOfModules.RingedSite
open RingedSite.Hom RingedSite.Hom.ModuleDerived

universe u

/- Remark 52.6.14 (Localization and derived completion): restriction to a slice preserves
derived completion maps for a finite-type ideal sheaf. -/

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasWeakSheafify J CommRingCat.{u}]
variable [J.WEqualsLocallyBijective CommRingCat.{u}]
variable {O : Sheaf J CommRingCat.{u}}

variable (I : Subobject (unitModule J O))
variable [(I : ringedSiteModuleCategory J O).IsFiniteType]
variable (U : C)  

-- The canonical comparison goes from the local completion to the restricted global completion.

-- The canonical comparison factors the restricted global completion map.

