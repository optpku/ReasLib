/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.Shift
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open DifferentialGradedBimodule
open scoped DifferentialGradedModule

noncomputable section

universe u v w x y

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, x} R} {B : CochainDGAlgebra.{u, y} R}

variable  (k : ℤ)

/- Remark 22.29.2 (0FQN): the sign-free comparison identifies the shift of
`M ⊗_A N` with `M[k] ⊗_A N`. -/

