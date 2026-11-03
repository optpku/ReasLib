/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials
public import ReasLib.AlgebraicGeometry.RingedSite.CommRing.Pullback

/-!
# Relative differentials of a morphism of ringed sites

This file is the geometric bridge from the generic same-site relative-differentials owner to a
bundled morphism of commutative ringed-site presentations.  Its notation is scoped but globally
reusable.
-/

@[expose] public section

open CategoryTheory
open SheafOfModules.RingedSite
open scoped RelativeDerivation

noncomputable section

universe u v

namespace RingedSite.Hom

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [JC.HasSheafCompose (forget₂ CommRingCat RingCat.{max u v})]
variable [JD.HasSheafCompose (forget₂ CommRingCat RingCat.{max u v})]
variable [HasWeakSheafify JC AddCommGrpCat.{max u v}]
variable [JC.WEqualsLocallyBijective AddCommGrpCat.{max u v}]
variable {O : Sheaf JC CommRingCat.{max u v}} {O' : Sheaf JD CommRingCat.{max u v}}

end RingedSite.Hom

-- Both data declarations are direct specializations of the generic universal construction.
