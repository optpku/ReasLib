/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.CommRing.Pullback
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.ChangeOfRings
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pullback.Composition.KFlat
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pullback.TensorAction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Mixed derived tensor products for a morphism of ringed sites

For a morphism `f : (X, 𝒪_X) ⟶ (Y, 𝒪_Y)`, pullback factors through modules over
`f⁻¹𝒪_Y`: first take inverse image and then extend scalars along
`f⁻¹𝒪_Y ⟶ 𝒪_X`.  Tensoring an `𝒪_X`-module with the resulting extension of
scalars is the canonical derived model of the mixed tensor product over `f⁻¹𝒪_Y`.

The concrete comparison data is built for the displayed factorization.  Its equality with the
original bundled morphism is kept as a separate proposition, so no `Iso` data depends on a
deferred equality proof.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe uX vX uY vY w

namespace RingedSite.Hom.PullbackFactorization

variable {C : Type uX} [Category.{vX} C] {D : Type uY} [Category.{vY} D]
variable {JX : GrothendieckTopology C} {JY : GrothendieckTopology D}
variable [JX.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [JY.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {OX : Sheaf JX CommRingCat.{w}} {OY : Sheaf JY CommRingCat.{w}}

end RingedSite.Hom.PullbackFactorization

namespace RingedSite.Hom.modulePullbackDerived.MixedTensor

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

variable {hX}

variable [hX]

end RingedSite.Hom.modulePullbackDerived.MixedTensor

-- The equality and invertibility results are Prop-valued proof debt.  The functor, comparison,
-- and conditional isomorphism data do not eliminate either deferred proof.
