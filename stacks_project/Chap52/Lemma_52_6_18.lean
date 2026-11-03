/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.Completion
public import stacks_project.Chap52.Lemma_52_6_7
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open ObjectProperty.FullSubcategory
open RingedSite
open RingedSite.ToposHom
open SheafOfModules.RingedSite
open RingedSite.Hom
open RingedSite.Hom.ModuleDerived

noncomputable section

universe uC vC uD vD w

namespace RingedSite.ToposHom.DerivedComplete

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [JC.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JD.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {O : Sheaf JC CommRingCat.{w}} {O' : Sheaf JD CommRingCat.{w}}
variable [UnivLE.{max uC vC, w}] [UnivLE.{max uD vD, w}]
variable [∀ X : C, HasWeakSheafify (JC.over X) AddCommGrpCat.{w}]
variable [∀ X : C, (JC.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [∀ X : D, HasWeakSheafify (JD.over X) AddCommGrpCat.{w}]
variable [∀ X : D, (JD.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]

/- Lemma 52.6.18 (1): derived pushforward preserves derived completeness. -/

/- Lemma 52.6.18 (2): derived pullback followed by completion is the left adjoint; no external reflector is required. -/

end RingedSite.ToposHom.DerivedComplete
