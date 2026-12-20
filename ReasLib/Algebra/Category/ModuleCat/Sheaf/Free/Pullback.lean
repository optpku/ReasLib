/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Presentation
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback of globally presented module sheaves

This file records the source-independent preservation of freeness, global generation, and global
presentations by a pullback of module sheaves.  The concrete transported generators and
presentations reuse Mathlib's `GeneratingSections.map` and `Presentation.map`; the only additional
input is that the pullback carries the unit module to the unit module.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u₁ u₂ v₁ v₂ u

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {F : C ⥤ D} [F.IsContinuous J K]
variable {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasSheafify K AddCommGrpCat.{u}]
variable [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable (f : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
variable [(pushforward f).IsRightAdjoint]

/-- The pullback of a free module sheaf is canonically free on the same indexing type whenever
the pullback comparison on unit modules is invertible. -/
@[stacks 03DF "free comparison"]
noncomputable def pullbackFreeIso [IsIso (pullbackObjUnitToUnit f)] (I : Type u) :
    (pullback f).obj (free I : SheafOfModules S) ≅ (free I : SheafOfModules R) :=
  (mapFreeIso (pullback f) I (asIso (pullbackObjUnitToUnit f)).symm).symm

/-- A family of global generators transported through pullback. -/
@[stacks 03DF "transported generators"]
noncomputable def GeneratingSections.pullback
    [IsIso (pullbackObjUnitToUnit f)] {ℱ : SheafOfModules S}
    (σ : ℱ.GeneratingSections) :
    ((pullback f).obj ℱ).GeneratingSections :=
  σ.map (SheafOfModules.pullback f) (asIso (pullbackObjUnitToUnit f)).symm

section Presentation

variable [HasSheafify J AddCommGrpCat.{u}]

/-- A global presentation transported through pullback using Mathlib's functorial presentation
construction.  The stronger source-side `HasSheafify` hypothesis is needed by that concrete
construction; the preservation predicates below retain the weaker source hypotheses. -/
@[stacks 03DF "transported presentation"]
noncomputable def Presentation.pullback
    [IsIso (pullbackObjUnitToUnit f)] {ℱ : SheafOfModules S} (P : ℱ.Presentation) :
    ((SheafOfModules.pullback f).obj ℱ).Presentation :=
  P.map (SheafOfModules.pullback f) (asIso (pullbackObjUnitToUnit f)).symm

end Presentation

end SheafOfModules
