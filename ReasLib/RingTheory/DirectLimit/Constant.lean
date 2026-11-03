/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Constant systems of commutative rings

This leaf identifies the directed direct limit of a constant commutative-ring
system with its value.  It is deliberately independent of any chosen base
algebra structure.
-/

@[expose] public section

universe u v w

noncomputable section

namespace Ring.DirectLimit

variable (A : Type u) [CommRing A]
variable (I : Type v) [Preorder I] [Nonempty I]

section Map

variable {A₁ : Type u} {A₂ : Type v} [CommRing A₁] [CommRing A₂]
variable (J : Type w) [Preorder J]

end Map

end Ring.DirectLimit
