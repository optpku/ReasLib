/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent.ExtPresentation
public import ReasLib.AlgebraicGeometry.RingedSite.FirstOrderThickening.Translate
public import ReasLib.AlgebraicGeometry.RingedSite.FirstOrderThickening.Difference

/-!
# Presented solutions of first-order thickenings

This module reexports polynomial presentation witnesses for the Ext^1 action of the naive
cotangent complex, together with graph-quotient translations and the difference module for
square-zero extensions of sheaves of rings.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Sheaf
open SheafOfModules.RingedSite SheafOfModules.RingedSite.NaiveCotangent
open scoped DerivedExt
noncomputable section
universe c v w

namespace SheafOfModules.RingedSite.FirstOrderThickening.Solution

-- Pin the same derived-category instance as the existing translation owner.
-- Local instance justification (defeq pin): all Ext and presentation maps use the standard derived quotient at the independent coefficient universe.
attribute [local instance] HasDerivedCategory.standard

variable {C : Type c} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [J.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [HasWeakSheafify J CommRingCat.{w}] [J.WEqualsLocallyBijective CommRingCat.{w}]
variable [HasSheafify J AddCommGrpCat.{w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O_B' O_B O : Sheaf J CommRingCat.{w}}
variable {π : O_B' ⟶ O_B} [IsLocallySurjective π]
variable {hπ : KernelIdeal.IsSquareZero π} {fSharp : O_B ⟶ O}
variable {G : SheafOfModules.{w} (ringSheaf J O)}

end SheafOfModules.RingedSite.FirstOrderThickening.Solution
