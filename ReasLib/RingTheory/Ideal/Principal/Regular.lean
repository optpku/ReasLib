/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Ring.NonZeroDivisors
public import ReasLib.RingTheory.Ideal.Principal

/-!
# Cancellation from principal ideal products

Multiplication by a nonzerodivisor can be cancelled when testing whether an ideal is principal.
This packages the commutative-algebra step used when determinantal ideals are compared up to a
visible regular factor.
@stack 0GSW
-/

@[expose] public section

open scoped nonZeroDivisors

universe u

namespace Ideal

variable {R : Type u} [CommRing R]

end Ideal
