/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.Galois.Notation
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Galois Actions on Tensor Products

This leaf owns the algebraic action obtained by applying an automorphism to the
left factor of a tensor product.  It makes no separability, algebraicity, or
topological assumptions, so later field-theory arguments can specialize it
without recreating the action on either the tensor product or its prime spectrum.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace Algebra.TensorProduct.Galois

variable {k : Type u} {L : Type v} {K : Type w}
variable [Field k] [Field L] [Field K] [Algebra k L] [Algebra k K]

end Algebra.TensorProduct.Galois
