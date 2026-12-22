/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction
public import Mathlib.CategoryTheory.CommSq

/-!
# Base change for relative differentials on a ringed site

A commutative square of commutative ring sheaves induces a canonical morphism on relative
differentials.  The construction is carried out on the sectionwise Kahler-differential
presheaves and then descended through the universal derivation.
-/

@[expose] public section

open CategoryTheory
open scoped RelativeDerivation SheafOfModules.RingedSite

noncomputable section

universe c v w

namespace SheafOfModules.RingedSite.RelativeDifferentials

variable {C : Type c} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {O₁ O₂ O₁' O₂' : Sheaf J CommRingCat.{w}}
variable {a : O₁ ⟶ O₁'} {phi : O₁ ⟶ O₂}
variable {phi' : O₁' ⟶ O₂'} {b : O₂ ⟶ O₂'}

/-- Restriction of module presheaves along the lower edge of a square of ring sheaves. -/
abbrev presheafRestriction (b : O₂ ⟶ O₂') :=
  PresheafOfModules.restrictScalars (Sheaf.ringSheafOfCommMap b).hom

end SheafOfModules.RingedSite.RelativeDifferentials
