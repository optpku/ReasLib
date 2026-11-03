/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Derivation.AdditiveMap
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SquareZeroExtension.Module
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Differentials.Conormal

/-!
# Conormal modules of square-zero extensions

The conormal sheaf of a locally surjective square-zero extension maps canonically into its
kernel module. Differences of compatible lifts that agree on the source kernel descend through
this map to relative derivations.
-/

@[expose] public section

open CategoryTheory Opposite
open SheafOfModules.RingedSite
open scoped RelativeDerivation

noncomputable section

universe c v w

namespace SheafOfModules.RingedSite.SquareZeroExtension

variable {C : Type c} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [J.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable [HasWeakSheafify J CommRingCat.{w}]
variable [J.WEqualsLocallyBijective CommRingCat.{w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {R B B₀ A Q : Sheaf J CommRingCat.{w}}

end SheafOfModules.RingedSite.SquareZeroExtension
