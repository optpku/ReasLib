/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.Functor.Homotopy
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open DifferentialGradedCategory
open DifferentialGradedBimodule

noncomputable section

universe u v w x y

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, x} R} {B : CochainDGAlgebra.{u, y} R}

/- Equation 22.33.0.1 (09LQ): tensoring by a differential graded `(A, B)`-bimodule induces
the displayed functor from right DG `A`-modules to right DG `B`-modules. -/

