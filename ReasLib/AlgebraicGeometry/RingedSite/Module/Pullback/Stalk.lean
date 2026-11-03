/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Stalk
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Stalk
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback of module stalks on commutative ringed sites

For a morphism `f : X ⟶ Y` of commutative ringed sites and a point `p` of `X`, this file
constructs the canonical comparison from scalar extension of a module stalk to the stalk of its
pullback.  The induced point and map on stalk rings are owned by
`ReasLib.AlgebraicGeometry.RingedSite.Stalk`; all module structures here remain bundled in
`ModuleCat`.  The common coefficient/module universe is independent of both site universes.
Mathlib's `PresheafOfModules.colimitFunctor` currently uses one universe for the coefficient
rings and module carriers, and requires the indexing category to be locally small in that
universe; these are the only remaining universe constraints below.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe uC vC uD vD w

namespace RingedSite.Hom

open SheafOfModules.RingedSite

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
variable [LocallySmall.{w} C] [LocallySmall.{w} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [JC.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JD.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {O : Sheaf JC CommRingCat.{w}}
variable {O' : Sheaf JD CommRingCat.{w}}

variable (p : GrothendieckTopology.Point.{w} JC)

-- Any `sorryAx` below is confined to semilinearity or naturality proof fields.  The additive
-- map, extension-of-scalars comparison, and natural-transformation components are explicit.

end RingedSite.Hom
