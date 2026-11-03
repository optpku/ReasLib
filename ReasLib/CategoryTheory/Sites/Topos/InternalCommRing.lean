/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRing.Sheaf.Internal
public import ReasLib.CategoryTheory.Sites.Topos.InternalRing
public import ReasLib.CategoryTheory.Sites.Topos.Morphism
import Mathlib.Tactic.CrossRefAttribute

/-!
# Inverse and direct image of commutative-ring sheaves

This module transports commutative-ring sheaves along a morphism of topoi and records the
underlying-ring comparisons and the resulting adjunction.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Sheaf
open CategoryTheory.Sheaf.InternalRing
open CategoryTheory.Sheaf.InternalCommRing

noncomputable section

universe u

namespace CategoryTheory.MorphismOfTopoiIn

section InverseImage

universe uC vC uD vD w

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [JC.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JD.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JC.HasSheafCompose (CategoryTheory.forget RingCat.{w})]
variable [JD.HasSheafCompose (CategoryTheory.forget RingCat.{w})]

end InverseImage

universe uC vC uD vD w

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}
variable [JC.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JD.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JC.HasSheafCompose (CategoryTheory.forget RingCat.{w})]
variable [JD.HasSheafCompose (CategoryTheory.forget RingCat.{w})]
variable [JC.HasSheafCompose (CategoryTheory.forget CommRingCat.{w})]
variable [JD.HasSheafCompose (CategoryTheory.forget CommRingCat.{w})]

section Composition

universe uE vE
variable {E : Type uE} [Category.{vE} E] {JE : GrothendieckTopology E}
variable [JE.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [JE.HasSheafCompose (forget RingCat.{w})]

end Composition

end CategoryTheory.MorphismOfTopoiIn

end
