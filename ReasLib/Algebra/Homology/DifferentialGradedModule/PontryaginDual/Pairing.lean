/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.PontryaginDual.Right

/-!
# Differential graded balanced pairings

The reusable content of the tensor-character adjunction can be expressed without choosing a
presentation of the balanced tensor product: a DG-balanced pairing is precisely a morphism into
the Pontryagin dual.  A tensor-product owner can use this as its universal-property target.
-/

@[expose] public section

noncomputable section

universe u v w x

open CategoryTheory

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, x} R}

namespace BalancedPairing

end BalancedPairing

end DifferentialGradedModule
