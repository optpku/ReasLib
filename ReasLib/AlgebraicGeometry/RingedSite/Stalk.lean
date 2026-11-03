/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.Ring.Sheaf.Point
public import ReasLib.AlgebraicGeometry.RingedSite.CommRing.Pullback
public import ReasLib.CategoryTheory.Sites.Point.MorphismOfSites
import Mathlib.Tactic.CrossRefAttribute

/-!
# Points and stalk maps of commutative ringed sites

This file owns the image of a site point under a morphism of commutative ringed sites and the
induced map on commutative stalk rings.  These constructions are independent of module pullback.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe uC vC uD vD w

namespace RingedSite.Hom

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [JC.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JD.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {O : Sheaf JC CommRingCat.{w}}
variable {O' : Sheaf JD CommRingCat.{w}}

variable (p : GrothendieckTopology.Point.{w} JC)

end RingedSite.Hom
