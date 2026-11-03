/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived.Composition.GroundTensor
import StacksCheckRecall

@[expose] public section

noncomputable section

open CategoryTheory
open DifferentialGradedBimodule

universe u

variable (R : Type u) [CommRing R]
variable {A B C : CochainDGAlgebra.{u, u} R}

/- Lemma 22.38.2 (0BZ8): if `A ⊗[R] C` represents `A ⊗[R]ᴸ C`, then for any
composable differential graded bimodules `N` and `N'`, their composite derived tensor functor
is represented by some differential graded `(A, C)`-bimodule. -/

