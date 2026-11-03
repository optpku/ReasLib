/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Completeness
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteType
public import ReasLib.CategoryTheory.ObjectProperty.Reflector

@[expose] public section

open CategoryTheory SheafOfModules.RingedSite

noncomputable section
universe u v w

namespace RingedSite.Hom.ModuleDerived.Completion

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {O : Sheaf J CommRingCat.{w}} [UnivLE.{max u v, w}]
variable [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{w}]
variable [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]

end RingedSite.Hom.ModuleDerived.Completion
