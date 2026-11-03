/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra.Base

/-!
# Constant systems of algebras

This leaf promotes the constant ring-system equivalence to a fixed-base
algebra equivalence.  It is separate from the general fixed-base direct-limit
API so that users who only need arbitrary algebra systems do not import this
special case.
-/

@[expose] public section

universe u v w

noncomputable section

namespace Ring.DirectLimit

variable {R : Type u} [CommRing R]
variable (A : Type v) [CommRing A] [Algebra R A]
variable (I : Type w) [Preorder I] [Nonempty I]

end Ring.DirectLimit
