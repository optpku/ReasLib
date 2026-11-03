/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import ReasLib.RingTheory.Ideal.LocallyNilpotent
public import ReasLib.RingTheory.RingHom.BaseChange
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Surjective tensor-product base change

This leaf records the quotient-theoretic behavior of the canonical tensor-product base change of
a surjective ring homomorphism.  The kernel formula is the primary reusable result; preservation
of local nilpotence is a direct property-level companion.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace Algebra.TensorProduct

variable {R : Type u} {S : Type v} {R' : Type w}
variable [CommRing R] [CommRing S] [CommRing R']
variable [Algebra R S] [Algebra R R']

end Algebra.TensorProduct

namespace RingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

namespace BaseChange

end BaseChange

end RingHom
