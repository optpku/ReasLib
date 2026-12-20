/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient
import Mathlib.Tactic.CrossRefAttribute

/-!
# Modules annihilated by an ideal sheaf

An ideal sheaf acts trivially on a module sheaf exactly when each section ideal acts trivially.
Such a module first descends to the sectionwise quotient presheaf, and module sheafification then
produces a module over the genuine quotient sheaf.  The underlying additive sheaf is compared
with the original module by the sheafification counit.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v w z

namespace SheafOfModules.RingedSite.IdealSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {O : Sheaf J CommRingCat.{w}}

/-- The ideal sheaf `I` annihilates the module sheaf `F` objectwise. -/
@[stacks 0H2K "ideal-sheaf annihilation"]
def IsAnnihilated
    (I : Subobject (unitModule J O))
    (F : ringedSiteModuleCategory.{u, v, z, w} J O) : Prop :=
  ∀ U : Cᵒᵖ,
    letI : Module (O.obj.obj U) (F.val.obj U) := (F.val.obj U).isModule
    Module.IsTorsionBySet (O.obj.obj U) (F.val.obj U)
      (sections I U : Set (O.obj.obj U))

namespace Quotient

/-- The canonical action of `O(U) / I(U)` on `F(U)` when `I` annihilates `F`. -/
noncomputable abbrev sectionModule
    (I : Subobject (unitModule J O))
    (F : ringedSiteModuleCategory.{u, v, z, w} J O)
    (h : IsAnnihilated I F) (U : Cᵒᵖ) :
    Module (sections I U) (F.val.obj U) :=
  letI : Module (O.obj.obj U) (F.val.obj U) := (F.val.obj U).isModule
  Module.IsTorsionBySet.module (I := IdealSheaf.sections I U) (h U)

/-- The quotient action on sections, exposed without changing the ambient instance environment. -/
noncomputable abbrev act
    (I : Subobject (unitModule J O))
    (F : ringedSiteModuleCategory.{u, v, z, w} J O)
    (h : IsAnnihilated I F) (U : Cᵒᵖ)
    (r : sections I U) (m : F.val.obj U) : F.val.obj U :=
  (sectionModule I F h U).smul r m

section Sheafification

variable [HasWeakSheafify J CommRingCat.{w}]
variable [J.WEqualsLocallyBijective CommRingCat.{w}]
variable [HasWeakSheafify J AddCommGrpCat.{z}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{z}]

end Sheafification

end Quotient

end SheafOfModules.RingedSite.IdealSheaf
