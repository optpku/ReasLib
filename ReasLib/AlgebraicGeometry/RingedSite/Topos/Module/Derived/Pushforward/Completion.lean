/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.Completeness
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.CompletionMap
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators

/-!
# Derived direct image and completion

This module re-exports the derived completeness and completion map interfaces for module
complexes on ringed sites and topoi. It brings these imports together with derived direct
image and the theory of generators for sheaves of modules.
-/

@[expose] public section

open CategoryTheory
open RingedSite
open RingedSite.ToposHom
open SheafOfModules.RingedSite

noncomputable section

universe uC vC uD vD w

open RingedSite.Hom.ModuleDerived

namespace RingedSite.ToposHom.modulePushforwardDerived

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [JC.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JD.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {O : Sheaf JC CommRingCat.{w}} {O' : Sheaf JD CommRingCat.{w}}
variable [UnivLE.{max uC vC, w}] [UnivLE.{max uD vD, w}]
variable [∀ X : C, HasWeakSheafify (JC.over X) AddCommGrpCat.{w}]
variable [∀ X : C, (JC.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]

end RingedSite.ToposHom.modulePushforwardDerived
