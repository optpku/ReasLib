/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Universal property of direct limits of commutative rings

This module re-exports Mathlib's direct limits of commutative rings and their canonical maps.
A family of ring homomorphisms from the components to a fixed commutative ring induces a unique
homomorphism out of the direct limit if the family is compatible with the transition maps.
The module also re-exports attributes for external mathematical cross-references.
-/

@[expose] public section

universe u v w

namespace Ring.DirectLimit

variable {ι : Type u} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
variable (A : ι → Type v) [∀ i, CommRing (A i)]
variable (φ : ∀ i j, i ≤ j → A i →+* A j) [DirectedSystem A (φ · · ·)]

end Ring.DirectLimit
