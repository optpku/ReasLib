/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.Functor
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.Endomorphism
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Endomorphism.Right

/-!
# Internal Hom from a Differential Graded Bimodule

For a differential graded `(A, B)`-bimodule `N`, this file constructs the right differential
graded `A`-module of homogeneous right-`B`-linear maps from `N` and the resulting fixed-source
DG functor `DGMod(B) -> DGMod(A)`.
-/

@[expose] public section

noncomputable section

universe u v w x

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedBimodule

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, w} R} {B : CochainDGAlgebra.{u, x} R}

end DifferentialGradedBimodule
