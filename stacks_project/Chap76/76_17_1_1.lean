/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Differentials
public import stacks_project.Chap76.Definition_76_6_5_Conormal
public import stacks_project.Chap76.Lemma_76_18_1_Thickening
public import stacks_project.Chap66.«66_26_0_1_Pushforward»
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom

variable {S : Scheme.{u}}

variable {B X X' Y : AlgebraicSpace S}
variable (hY : Y ⟶ B) (a : X ⟶ Y) (iX : X ⟶ X') 

/- 76.17.1.1: the `B`-relative derivation `D` into `a_* C_{X/X'}` factors through
the universal relative differential and its descended `𝒪_Y`-linear map `θ`.
The relative differential sheaf here is that of the inverse-image structure map
`inverseImageStructureSheafHom hY`, namely `Ω_{Y/B}`, not a different differential object.
Postcomposition applies the universal differential first and `θ` second. -/

end AlgebraicGeometry.AlgebraicSpace.Hom
