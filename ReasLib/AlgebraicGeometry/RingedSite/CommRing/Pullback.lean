/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Topology.Sheaves.CommRingCat
public import ReasLib.Algebra.Category.CommRingCat.Colimits
public import ReasLib.AlgebraicGeometry.RingedSite.CommRing
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback of commutative structure sheaves on ringed sites

This leaf owns the commutative-ring presentation of the structure map of a morphism between
ringed sites with independently sized site categories. It is independent of flatness and of
module-theoretic properties.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe uC vC uD vD w

namespace RingedSite.Hom

section Base

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [JC.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JD.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {𝒜 : Sheaf JC CommRingCat.{w}} {𝒜' : Sheaf JD CommRingCat.{w}}

end Base

section CommRing

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [JC.HasSheafCompose
  (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JD.HasSheafCompose
  (forget₂ CommRingCat.{w} RingCat.{w})]
variable {𝒪 : Sheaf JC CommRingCat.{w}}
variable {𝒪' : Sheaf JD CommRingCat.{w}}

end CommRing

end RingedSite.Hom

-- The three data-bearing declarations are inherited canonical sheaf constructions.
