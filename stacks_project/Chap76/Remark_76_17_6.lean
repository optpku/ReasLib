/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Deformation.IdentityTarget
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Deformation.Action
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open AlgebraicGeometry.AlgebraicSpace.Hom.Deformation

noncomputable section

universe u

/- Remark 76.17.6 (1): when the target thickening is `𝟙 Y`, every prescribed
conormal map `A : a^* C_{Y/Y} ⟶ C_{X/X'}` is zero. -/

/- Remark 76.17.6 (2): for the identity target thickening, the sheaf of
Lemma 76.17.4 is the rule sending `U'` to the set of morphisms `U' ⟶ Y` over `B`
that restrict to `a` on `U`. -/

section

variable {S : Scheme.{u}} {B X X' Y : AlgebraicSpace S}
variable (sX' : X' ⟶ B) (sY : Y ⟶ B)
variable (iX : X ⟶ X') (a : X ⟶ Y)

/- Remark 76.17.6 (3): identifying sheaves on `X` and `X'` via 76.9.1.1, the
sheaf `parameterSheaf sY iX (𝟙 Y) a` of `Hom_𝒪_X(a^* Ω_{Y/B}, C_{X/X'})` acts
on this identity-target sheaf of compatible lifts. -/

end
