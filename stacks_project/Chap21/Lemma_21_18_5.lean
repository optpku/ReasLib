/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pullback.MixedTensor
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 21.18.5

The reusable owner factors pullback through modules over `f⁻¹𝒪_Y` and models the mixed derived
tensor product by derived extension of scalars followed by the canonical K-flat tensor product over
`𝒪_X`.  The chapter entry only recalls the canonical comparison and its isomorphism views.
-/

open CategoryTheory RingedSite.Hom
open CategoryTheory.MonoidalCategory

noncomputable section

universe uX vX uY vY w

variable {C : Type uX} [Category.{vX} C] {D : Type uY} [Category.{vY} D]
variable {JX : GrothendieckTopology C} {JY : GrothendieckTopology D}
variable [JX.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [JY.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {OX : Sheaf JX CommRingCat.{w}} {OY : Sheaf JY CommRingCat.{w}}
variable [HasWeakSheafify JX AddCommGrpCat.{w}]
  [JX.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify JY AddCommGrpCat.{w}]
  [JY.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [hX : UnivLE.{max uX vX, w}] [hY : UnivLE.{max uY vY, w}]

/- Lemma 21.18.5 (08I6): the canonical bifunctorial comparison identifies tensor with factorized
derived pullback and the mixed tensor over the inverse-image structure sheaf. -/

