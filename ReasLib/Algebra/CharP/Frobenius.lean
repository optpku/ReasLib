/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.CharP.Lemmas

/-!
# Frobenius when a prime vanishes

This leaf defines the prime-power endomorphism of a commutative ring under the
condition that the prime vanishes in the ring.
-/

@[expose] public section

universe u v

namespace RingHom

/-- A ring homomorphism transports the vanishing of a natural-number cast. -/
theorem natCast_eq_zero_of_eq_zero {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    (n : ℕ) (f : A →+* B) (h : (n : A) = 0) : (n : B) = 0 := by
  rw [← map_natCast f n, h, map_zero]

end RingHom
