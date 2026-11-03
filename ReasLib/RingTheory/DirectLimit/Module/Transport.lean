/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Comparison
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Transport of modules across ring direct-limit presentations

This leaf packages the scalar actions needed to transport a base-changed
module through an equivalence from a ring direct-limit presentation to another
ring. The actions are selected locally because they depend on the chosen stage
and ring equivalence, rather than being canonical global instances.
-/

@[expose] public section

open scoped TensorProduct

universe u v w x y

noncomputable section

namespace Ring.DirectLimit.Module.Transport

variable {I : Type u} [Preorder I]
variable {R : I → Type v} [∀ i, CommRing (R i)]
variable (f : ∀ i j, i ≤ j → R i →+* R j)

end Ring.DirectLimit.Module.Transport
