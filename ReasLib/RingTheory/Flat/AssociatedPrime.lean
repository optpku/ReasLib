/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.Topology.Inseparable
public import ReasLib.RingTheory.Ideal.AssociatedPrime.BaseChange.Flat

/-!
# Flatness and associated primes

Criteria relating preservation of nonzerodivisors, flatness after total-quotient-ring base
change, and flatness at associated primes.
-/

@[expose] public section

open scoped TensorProduct

universe u v

namespace RingHom.Flat

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
  [IsNoetherianRing A] [IsNoetherianRing B]

end RingHom.Flat
