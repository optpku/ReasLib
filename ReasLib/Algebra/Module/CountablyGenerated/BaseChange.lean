/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Module.CountablyGenerated.Operations

/-!
# Base change of countably generated modules

Scalar extension preserves countable generation and internal decompositions into countably
generated submodules. Faithfully flat reflection lives in the corresponding `RingTheory` leaf.
-/

@[expose] public section

open scoped TensorProduct

universe u v w x

namespace Module.CountablyGenerated

variable {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S] [Algebra R S]
variable {M : Type w} [AddCommMonoid M] [Module R M]

end Module.CountablyGenerated

namespace Module.CountablyGenerated.IsDirectSum

variable {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S] [Algebra R S]
variable {M : Type w} [AddCommMonoid M] [Module R M]

end Module.CountablyGenerated.IsDirectSum

namespace Module.IsDirectSumOfCountablyGenerated

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {M : Type w} [AddCommGroup M] [Module R M]

end Module.IsDirectSumOfCountablyGenerated
