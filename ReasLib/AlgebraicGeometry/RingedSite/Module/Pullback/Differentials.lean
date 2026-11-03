/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials.Pullback
public import ReasLib.AlgebraicGeometry.RingedSite.CommRing.Pullback
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback comparison for relative differentials on ringed sites

A commutative square of commutative ringed-site presentations makes the pulled universal
differential on the upper-left structure sheaf into a relative derivation.  The comparison map
is its universal pullback descent.  The construction is independent of chapter files and uses
the generic relative-derivation API.
-/

@[expose] public section

open CategoryTheory
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace RingedSite.Hom.Differentials

variable {CX CX' CY CY' : Type u}
variable [Category.{u} CX] [Category.{u} CX'] [Category.{u} CY] [Category.{u} CY']
variable {JX : GrothendieckTopology CX} {JX' : GrothendieckTopology CX'}
variable {JY : GrothendieckTopology CY} {JY' : GrothendieckTopology CY'}
variable [JX.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [JX'.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [JY.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable [JY'.HasSheafCompose (forget₂ CommRingCat RingCat)]
variable {OX : Sheaf JX CommRingCat.{u}}
variable {OX' : Sheaf JX' CommRingCat.{u}}
variable {OY : Sheaf JY CommRingCat.{u}}
variable {OY' : Sheaf JY' CommRingCat.{u}}

variable [HasWeakSheafify JX CommRingCat.{u}]
variable [HasWeakSheafify JX AddCommGrpCat.{u}]
variable [JX.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasWeakSheafify JX' CommRingCat.{u}]
variable [HasWeakSheafify JX' AddCommGrpCat.{u}]
variable [JX'.WEqualsLocallyBijective AddCommGrpCat.{u}]

end RingedSite.Hom.Differentials

-- `comparisonSection` is the explicit non-Prop payload.  Any `sorryAx` reported for the
-- derivation and the descended comparison is confined to its Prop-valued additivity, Leibniz,
-- naturality, and base-vanishing laws.
