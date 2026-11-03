/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import stacks_project.Chap42.«42_37_1_1_FundamentalCycle»
public import stacks_project.Chap42.Lemma_42_54_2_BivariantClass
public import ReasLib.AlgebraicGeometry.BivariantClass.VirtualNormalBundle.Fundamental
public import ReasLib.AlgebraicGeometry.ChowGroup.Total

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle

/-- An excess-intersection square remains cartesian on the induced morphisms in `Over S`. -/
theorem isPullback_overHom
    {S X Y Z W : Scheme.{u}}
    {pX : X ⟶ S} {pY : Y ⟶ S} {pZ : Z ⟶ S} {pW : W ⟶ S}
    {i : Z ⟶ X} (hi : i ≫ pX = pZ)
    {f : Y ⟶ X} (hf : f ≫ pX = pY)
    {j : W ⟶ Z} (hj : j ≫ pZ = pW)
    {i' : W ⟶ Y} (hi' : i' ≫ pY = pW)
    (square : IsPullback j i' i f) :
    IsPullback
      (Over.homMk j hj : Over.mk pW ⟶ Over.mk pZ).left
      (Over.homMk i' hi' : Over.mk pW ⟶ Over.mk pY).left
      (overHom pZ pX i hi).left
      (Over.homMk f hf : Over.mk pY ⟶ Over.mk pX).left := square

/- Lemma 42.54.5: in an excess-intersection square, if `Y` has `δ`-dimension `n`
and the conormal sheaf of `W := Y ×_X Z` over `Y` has constant rank `r`, then
`c(Z ⟶ X, 𝒩) ∩ [Y]ₙ = c_top(ℰ) ∩ [W]ₙ₋ᵣ` in `CH_*(W)`. -/

end AlgebraicGeometry.Scheme.Hom.VirtualNormalBundle
