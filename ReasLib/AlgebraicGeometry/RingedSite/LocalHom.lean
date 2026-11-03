/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.Ring.Sheaf.LocalHom
public import ReasLib.AlgebraicGeometry.RingedSite.CommRing
public import ReasLib.AlgebraicGeometry.RingedSite.CommRing.Pullback
import Mathlib.Tactic.CrossRefAttribute

/-!
# Local morphisms of commutative ringed sites

The locality predicate is owned by the bundled morphism of ringed-site presentations.  Its
meaning is locality of the canonical inverse-image structure-sheaf map between independently
sized site categories, so consumers do not carry a separate raw structure map.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe uC vC uD vD w

namespace RingedSite.Hom

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [JC.HasSheafCompose
  (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JD.HasSheafCompose
  (forget₂ CommRingCat.{w} RingCat.{w})]
variable {𝒪C : Sheaf JC CommRingCat.{w}}
variable {𝒪D : Sheaf JD CommRingCat.{w}}

end RingedSite.Hom
