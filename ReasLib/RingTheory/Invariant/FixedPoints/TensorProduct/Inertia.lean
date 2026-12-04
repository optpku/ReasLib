/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.RingTheory.Ideal.Over
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAction

/-!
# Right-factor actions on tensor products and ideals lying over ideals

This module re-exports the scoped algebra structure on a tensor product over its right
factor and the algebra endomorphisms induced by a monoid acting on that factor.
It also re-exports the relation that one ideal lies over another when its contraction
along the algebra map is the given ideal.
-/

@[expose] public section

open scoped TensorProduct Algebra.TensorProduct.Right Algebra.TensorProduct.RightAction

universe u v w

namespace FixedPoints.Tensor

variable {R : Type u} {G : Type v} {A : Type w}
variable [CommRing R] [Group G] [MulSemiringAction G R]
variable [CommRing A] [Algebra (FixedPoints.subring R G) A]

end FixedPoints.Tensor
