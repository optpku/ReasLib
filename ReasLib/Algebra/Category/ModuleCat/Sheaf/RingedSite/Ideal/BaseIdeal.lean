/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.OverBase
public import ReasLib.RingTheory.Ideal.FiniteGeneration.Family
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.ExtendedCech
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteType

/-!
# Imports for ideal sheaves on ringed sites

This module collects the global-sections infrastructure over a commutative base ring,
finite indexed generating families for ideals, and finite-type sheaves of modules.
It also re-exports the extended alternating Čech complex associated to a finite family
of global sections of the structure sheaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Sheaf.CommAlg
open SheafOfModules.RingedSite

noncomputable section

universe w

namespace SheafOfModules.RingedSite.IdealSheaf

open SheafOfModules.RingedSite.ExtendedCech

variable {A : Type w} [CommRing A]
variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ (CommAlgCat.{w} A) CommRingCat.{w})]
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [J.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify J CommRingCat.{w}]
variable [J.WEqualsLocallyBijective CommRingCat.{w}]
variable (O : Sheaf J (CommAlgCat.{w} A))

end SheafOfModules.RingedSite.IdealSheaf
