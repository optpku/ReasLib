/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.Completeness
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Completion
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteType
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.Pullback
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.CategoryTheory.ObjectProperty.Reflector
import Mathlib.Tactic.CrossRefAttribute

/-!
# Imports for derived completion on ringed topoi

This module brings together the derived completeness and completion interfaces
for sheaves of modules and the derived pullback along morphisms of ringed topoi.
It also re-exports finite-type conditions for sheaves of modules and categorical
tools for restricting functors to full subcategories and reflecting into them.
-/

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

end RingedSite.ToposHom.DerivedComplete
