/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra.Tail
public import ReasLib.RingTheory.DirectLimit.Algebra.Tensor
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Tensor products over cofinal tails

This leaf gives the tensor-product form of the canonical map from a tail stage
to a full directed direct limit.  The chosen tail base stage is explicit: it
selects the algebra actions used by the tensor products.
-/

@[expose] public section

open scoped TensorProduct

universe u v w

noncomputable section

namespace Ring.DirectLimit.Algebra.Tail.Tensor

variable {I : Type u} [Preorder I]
variable {A : I → Type v} [∀ i, CommRing (A i)]

end Ring.DirectLimit.Algebra.Tail.Tensor
