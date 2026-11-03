/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import stacks_project.Chap52.Lemma_52_6_1
public import stacks_project.Chap52.Lemma_52_6_11
public import stacks_project.Chap52.«52_7_0_1_Completion»
public import ReasLib.Algebra.Homology.CochainComplex.Nat.Derived
public import ReasLib.CategoryTheory.Monoidal.Closed.Functoriality
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.CechCompletion
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open SheafOfModules.RingedSite SheafOfModules.RingedSite.ExtendedCech

noncomputable section

universe u

namespace RingedSite.Hom.ModuleDerived
namespace CechCompletion

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasWeakSheafify J CommRingCat.{u}]
variable [J.WEqualsLocallyBijective CommRingCat.{u}]
variable {O : Sheaf J CommRingCat.{u}}

section Compatibility

end Compatibility

/- Lemma 52.6.8: a finitely globally generated ideal sheaf admits universal derived
completion, functorially computed by sheaf internal Hom from the extended alternating Čech
complex. -/

end CechCompletion
end RingedSite.Hom.ModuleDerived
