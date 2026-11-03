/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Topology.Sheaves.CommRingCat
public import ReasLib.AlgebraicGeometry.RingedSite.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Commutative ringed-site presentations

A continuous site functor together with a map from the inverse-image structure sheaf determines a
morphism of commutative ringed-site presentations.  Keeping this constructor explicit removes the
need for downstream APIs to carry a raw `F`, two sheaves, and an unrelated `fSharp` separately.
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
variable {𝒪C : Sheaf JC CommRingCat.{w}}
variable {𝒪D : Sheaf JD CommRingCat.{w}}

end RingedSite.Hom
