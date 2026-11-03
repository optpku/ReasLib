/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Deformation.PullbackThickening
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open AlgebraicGeometry.AlgebraicSpace.Hom.Deformation

noncomputable section

universe u

/- Remark 76.17.7 (1): if `B` is a thickening `Z ⊂ Z' = B` and
`Y = Z ×_{Z'} Y'`, then `A : a^* C_{Y/Y'} ⟶ C_{X/X'}` is uniquely determined
by `a`. -/

/- Remark 76.17.7 (2): in this special case the sheaf of Lemma 76.17.4 is the
rule sending `U'` to morphisms `a' : U' ⟶ Y'` over `Z'` with `a'|_U = a|_U`. -/

/- Remark 76.17.7 (3): the sheaf `Hom_𝒪_X(a^* Ω_{Y/Z}, C_{X/X'})` acts on this
sheaf of restricted lifts. -/

-- The acting sheaf is the canonical parameter sheaf specialized to the closed base.
section
variable {S : Scheme.{u}} {Z X X' Y : AlgebraicSpace S}
    (h : Y ⟶ Z) (iX : X ⟶ X') (a : X ⟶ Y) 

end
