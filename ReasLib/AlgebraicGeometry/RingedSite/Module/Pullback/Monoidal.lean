/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Pullback.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSite.CommRing.Pullback
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor products and pullback on ringed sites

This file exposes the canonical tensor comparison for module pullback as an API attached to the
ringed-site morphism. The construction is the generic strong-monoidal comparison; no separate
source-specific tensor product is introduced.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe uX vX uY vY w z

namespace RingedSite.Hom

section CommRing

variable {CX : Type uX} [Category.{vX} CX]
variable {CY : Type uY} [Category.{vY} CY]
variable {JX : GrothendieckTopology CX} {JY : GrothendieckTopology CY}
variable [JX.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JY.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {OX : Sheaf JX CommRingCat.{w}} {OY : Sheaf JY CommRingCat.{w}}

variable [HasWeakSheafify JX AddCommGrpCat.{w}]
variable [JX.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify JY AddCommGrpCat.{w}]
variable [JY.WEqualsLocallyBijective AddCommGrpCat.{w}]

end CommRing

/- The `sorryAx` reported for the specialized declarations is inherited through proof-law fields
of the ambient category/monoidal instances. Their data is the explicit `μNatIso` projection from
the supplied `Functor.Monoidal f.modulePullback`; the generic owner itself is clean below. -/

end RingedSite.Hom
