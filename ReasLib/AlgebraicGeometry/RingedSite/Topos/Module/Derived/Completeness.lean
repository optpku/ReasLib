/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Completeness
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Ideal
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.Pushforward
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived completeness for modules on ringed topoi

This module collects the imports for derived completeness on ringed sites, ideal sheaves on
ringed topoi, and derived direct image for morphisms of ringed topoi. The completeness
imports provide access to localization away from sections and to homotopy limits.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.LeftExactAdjunction
open CategoryTheory.MorphismOfTopoiIn
open CategoryTheory.Sheaf
open CategoryTheory.Sheaf.InternalRing
open RingedSite
open SheafOfModules.RingedSite

noncomputable section

universe uC vC uD vD w

open RingedSite.Hom.ModuleDerived
open RingedSite.Hom

open RingedSite.ToposHom

namespace RingedSite.ToposHom.modulePushforwardDerived

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [JC.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JD.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {O : Sheaf JC CommRingCat.{w}} {O' : Sheaf JD CommRingCat.{w}}
variable [UnivLE.{max uC vC, w}] [UnivLE.{max uD vD, w}]

end RingedSite.ToposHom.modulePushforwardDerived
