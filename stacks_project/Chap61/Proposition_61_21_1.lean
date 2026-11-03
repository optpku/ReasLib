/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.SheafCompleteness
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.SheafCompleteness.BoundedReduction

/-!
# Proposition 61.21.1

Derived completeness of sheaves of `Λ`-modules on a site with enough weakly
contractible objects.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.ObjectProperty
open SheafOfModules.RingedSite SheafOfModules.RingedSite.IdealSheaf
open RingedSite.Hom.ModuleDerived RingedSite.Hom.ModuleDerived.ConstantCompletion

noncomputable section

universe u

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
variable [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
variable [J.HasSheafCompose (forget₂ RingCat.{u} AddCommGrpCat.{u})]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasWeakSheafify J CommRingCat.{u}]
variable [J.WEqualsLocallyBijective CommRingCat.{u}]
variable {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ]
variable (I : Ideal Λ)

/- Proposition 61.21.1 (1): derived-complete sheaves form a weak Serre class. -/

/- Proposition 61.21.1 (2): adic completeness is derived completeness and vanishing
of the intersection of the ideal-power submodules. -/

/- Proposition 61.21.1 (3): the completed constant unit sheaf is derived complete. -/

/- Proposition 61.21.1 (4): sequential inverse limits preserve derived completeness. -/

/- Proposition 61.21.1 (5): derived completeness is detected on all cohomology sheaves. -/

section BoundedReduction

/- Proposition 61.21.1 (6): reduction modulo the ideal detects boundedness above
for a derived-complete object. -/

/- Proposition 61.21.1 (7): finite Tor dimension of the reduction modulo the ideal
implies boundedness of a derived-complete object. -/

end BoundedReduction
