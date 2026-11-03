/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Deformation.Action
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open AlgebraicGeometry.AlgebraicSpace.Hom.Deformation

noncomputable section

universe u

variable {S : Scheme.{u}} {B X X' Y Y' : AlgebraicSpace S}
variable (sX' : X' ⟶ B) (sY' : Y' ⟶ B)
variable (iX : X ⟶ X') (iY : Y ⟶ Y') (a : X ⟶ Y)

/- Lemma 76.17.5: Same notation and assumptions as in Lemma 76.17.4.
Identifying sheaves on X and X' via 76.9.1.1, the sheaf
Hom_𝒪_X (a^* Ω_{Y/B}, C_{X/X'}) acts on the sheaf of compatible lifts. -/

/- The zero parameter fixes every compatible lift. -/

/- Addition of parameters gives successive perturbations. -/

/- Perturbations commute with restriction on the spaces-étale site. -/

/- Lemma 76.17.5 (2): The action is simply transitive for any object U' of
(X')_spaces,étale over which the sheaf of compatible lifts has a section. -/

