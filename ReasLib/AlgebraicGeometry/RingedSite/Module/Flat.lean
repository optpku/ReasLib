/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Flat
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSite.CommRing.Pullback

/-!
# Flat modules and flat morphisms of ringed sites

This module owns categorical flatness of ringed-site morphisms, its exact
pullback API, and the bridge to flatness of the inverse-image structure map
for commutative presentations.  The same-site tensor-flatness owner is
`ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Flat`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe uX vX uY vY w z

namespace RingedSite.Hom

section

end

end RingedSite.Hom

namespace RingedSite.Hom

section CommPresentations

variable {C : Type uX} [Category.{vX} C] {D : Type uY} [Category.{vY} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [JC.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JD.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify JC AddCommGrpCat.{w}]
variable [JC.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {𝒪 : Sheaf JC CommRingCat.{w}}
variable {𝒪' : Sheaf JD CommRingCat.{w}}

end CommPresentations

end RingedSite.Hom

namespace SheafOfModules.RingedSite

section FlatOver

variable {C : Type uX} [Category.{vX} C] {D : Type uY} [Category.{vY} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [JC.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JD.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify JC AddCommGrpCat.{w}]
variable [JC.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {𝒪 : Sheaf JC CommRingCat.{w}}
variable {𝒪' : Sheaf JD CommRingCat.{w}}

namespace IsFlatOver

end IsFlatOver

end FlatOver

end SheafOfModules.RingedSite
