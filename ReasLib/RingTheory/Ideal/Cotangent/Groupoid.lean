/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RingTheory.Ideal.Cotangent

@[expose] public section

/-!
# Cotangent maps for groupoid rings

The groupoid composition and inversion laws induce the diagonal and negation maps on the
cotangent modules of the identity ideals.
-/

universe u v w

namespace Ideal.Cotangent.Groupoid

variable {A : Type u} {B : Type v} {C : Type w}
variable [CommRing A] [CommRing B] [CommRing C]

end Ideal.Cotangent.Groupoid
