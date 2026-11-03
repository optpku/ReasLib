/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived.Composition.AlgebraTensor
import StacksCheckRecall

@[expose] public section

noncomputable section

open CategoryTheory

universe u v

variable {R : Type u} [CommRing R]
variable {A B C : CochainDGAlgebra.{u, v} R}

/- Lemma 22.34.2 (0BZ5): invertibility of the algebra-tensor comparison implies that every
composite of derived tensor functors is represented by a differential graded bimodule. -/

