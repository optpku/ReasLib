/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Left.Forget
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Regular

/-!
# External Tensor Bimodules of Differential Graded Algebras

The tensor DGA `A.opposite ⊗[R] B`, acting on itself, is the canonical differential graded
`(A, B)`-bimodule with underlying complex `A ⊗[R] B`.  This file owns that construction
independently of any derived-composition application.
-/

@[expose] public section

noncomputable section

universe u v

namespace DifferentialGradedBimodule.Tensor

variable {R : Type u} [CommRing R]

end DifferentialGradedBimodule.Tensor
