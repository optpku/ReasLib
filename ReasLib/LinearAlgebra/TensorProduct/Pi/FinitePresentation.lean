/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite Presentation and Tensor Products of Families

This file characterizes finitely presented modules by the canonical comparison
from tensoring a product to the product of the tensor products.  The forward
API is stated over commutative semirings and with independent universes; the
converse is isolated in the ring setting where the finite-presentation
criterion is available.
-/

@[expose] public section

open scoped TensorProduct

universe u v w x

namespace TensorProduct

section Naturality

variable {R : Type u} [CommSemiring R]
variable {X : Type v} [AddCommMonoid X] [Module R X]
variable {Y : Type w} [AddCommMonoid Y] [Module R Y]

end Naturality

end TensorProduct

namespace Module.Finite

end Module.Finite

namespace Module.FinitePresentation

section Semiring

variable {R : Type u} [CommSemiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]

end Semiring

end Module.FinitePresentation

namespace Module.FinitePresentation

section Ring

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Ring

end Module.FinitePresentation
