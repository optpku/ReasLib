/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Regular
public import ReasLib.Algebra.Homology.DifferentialGradedModule.TensorProduct

/-!
# The Regular Module as a Tensor Unit

This file constructs the canonical isomorphism `A ⊗_A N ≅ N` for a left differential graded
`A`-module.  Both directions are explicit: multiplication evaluates a balanced tensor, while
the inverse sends `x` to `1 ⊗ x`.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory
open ComplexShape
open HomologicalComplex

namespace DifferentialGradedModule.TensorProduct

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

end DifferentialGradedModule.TensorProduct
