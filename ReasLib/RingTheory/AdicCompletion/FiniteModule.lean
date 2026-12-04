/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

/-!
# Adic completion of finite modules

This module re-exports the comparison map from the tensor product of a module
with the completed base ring to the completed module. The map is surjective
for finite modules and is an isomorphism for finite modules over a Noetherian
ring. The import also provides flatness of the completion of a Noetherian ring.
-/

@[expose] public section

universe u v

namespace AdicCompletion

variable {A : Type u} [CommRing A] {I : Ideal A}
variable {M : Type v} [AddCommGroup M] [Module A M]

end AdicCompletion
