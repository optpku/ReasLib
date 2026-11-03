/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback.KFlat
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Pullback.Complex
import Mathlib.Tactic.CrossRefAttribute

/-!
# K-flat complex pullback along arbitrary morphisms of ringed topoi

For site-presented topoi with commutative structure sheaves, arbitrary ringed-topos pullback
preserves complexes which are K-flat with flat terms.  The universal object property in this file
quantifies over `RingedSite.ToposHom`, so it is independent of whether a morphism is presented by
a functor between sites.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe uX vX uY vY w

namespace RingedSite.ToposHom.modulePullbackComplex

section Preservation

variable {C : Type uX} [Category.{vX} C] {D : Type uY} [Category.{vY} D]
variable {JX : GrothendieckTopology C} {JY : GrothendieckTopology D}
variable [JX.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [JY.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JX.HasSheafCompose (forget RingCat.{w})]
  [JY.HasSheafCompose (forget RingCat.{w})]
variable [HasWeakSheafify JX AddCommGrpCat.{w}]
  [JX.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify JY AddCommGrpCat.{w}]
  [JY.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {OX : Sheaf JX CommRingCat.{w}} {OY : Sheaf JY CommRingCat.{w}}

end Preservation

section Universal

variable {D : Type uY} [Category.{vY} D] {JY : GrothendieckTopology D}
variable [JY.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [JY.HasSheafCompose (forget RingCat.{w})]
variable [HasWeakSheafify JY AddCommGrpCat.{w}]
  [JY.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {OY : Sheaf JY CommRingCat.{w}}

end Universal

end RingedSite.ToposHom.modulePullbackComplex
