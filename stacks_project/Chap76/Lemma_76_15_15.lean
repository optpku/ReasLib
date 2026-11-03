/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.UniversalFirstOrder.ComparisonPullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.UniversalFirstOrder.Transitivity
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits

noncomputable section

universe u

variable {S : Scheme.{u}}
variable {X Y Z Z' Y' : AlgebraicSpace S}
variable (iZ : Z ⟶ Z') (fZ : Z' ⟶ X) (iY : Y ⟶ Y') (fY : Y' ⟶ X)
variable (i : Z ⟶ Y)

variable [FormallyUnramified (iZ ≫ fZ)] [FormallyUnramified (iY ≫ fY)]
variable [FormallyUnramified i]
variable (sq : CommSq i (iZ ≫ fZ) (iY ≫ fY) (𝟙 X))

/- The morphism `Z' ⟶ Y'` of Lemma 76.15.8 on the identity square over `X`. -/

/- Lemma 76.15.15 (1): If `Z ⊂ Z'` and `Y ⊂ Y'` are universal first-order
thickenings over `X`, then the Lemma 76.15.8 comparison gives a morphism
`Z' ⟶ Y'` and `Y ×_{Y'} Z'` is a universal first-order thickening of `Z`
over `Y`. -/

/- Lemma 76.15.15 (2): There is a canonical exact sequence
`i^* C_{Y/X} ⟶ C_{Z/X} ⟶ C_{Z/Y} ⟶ 0` whose maps come from Lemma 76.15.8. -/

