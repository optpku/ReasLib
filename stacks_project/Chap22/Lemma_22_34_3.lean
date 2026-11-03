/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived.Composition.KFlat
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

variable {R : Type u} [CommRing R]
variable (A B C : CochainDGAlgebra.{u, u} R)

/- Lemma 22.34.3 (1) (09S4): if `C` is K-flat over `R`, the canonical map
`(A ⊗[R] B)_B ⊗_Bᴸ {}_B(B ⊗[R] C)_C ⟶ A ⊗[R] (B ⊗[R] C)` is invertible. -/

/- Lemma 22.34.3 (2) (09S4): under the same K-flatness hypothesis, the conclusion of
Lemma 22.34.2 holds for every pair of composable differential graded bimodules. -/

