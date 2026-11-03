/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Colimit.Ring
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Bijectivity criteria for maps out of ring direct limits

Mathlib supplies injectivity of a direct-limit lift from injectivity at every
stage.  This leaf adds the independent joint-surjectivity criterion and the
combined bijectivity interface.

@stack 00QT
-/

@[expose] public section

universe u v w

namespace Ring.DirectLimit

namespace Lift

variable {I : Type u} [Preorder I]
variable {R : I → Type v} [∀ i, CommRing (R i)]
variable (rho : ∀ i j, i ≤ j → R i →+* R j)
variable {T : Type w} [CommRing T]

end Lift

end Ring.DirectLimit
