/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Differentials.BaseChange
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative differentials and sheafification

This file compares sheafification of the sectionwise Kähler-differential
presheaf with the relative-differentials sheaf formed after sheafifying the
two commutative-ring presheaves.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace SheafOfModules.RingedSite.RelativeDifferentials.Sheafification

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J CommRingCat.{max u v}]
variable [J.WEqualsLocallyBijective CommRingCat.{max u v}]
variable [HasWeakSheafify J AddCommGrpCat.{max u v}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {O₁ O₂ : Cᵒᵖ ⥤ CommRingCat.{max u v}}

/-- The morphism of commutative-ring sheaves obtained by sheafifying a
morphism of commutative-ring presheaves. -/
abbrev ringMap (phi : O₁ ⟶ O₂) :
    PresheafOfModules.commRingSheafification J O₁ ⟶
      PresheafOfModules.commRingSheafification J O₂ :=
  PresheafOfModules.commRingSheafificationMap J phi

/-- The relative-differentials sheaf formed after sheafifying the two ring
presheaves. -/
abbrev afterSheafification (phi : O₁ ⟶ O₂) :
    ringedSiteModuleCategory J
      (PresheafOfModules.commRingSheafification J O₂) :=
  relativeDifferentials (ringMap J phi)

end SheafOfModules.RingedSite.RelativeDifferentials.Sheafification
