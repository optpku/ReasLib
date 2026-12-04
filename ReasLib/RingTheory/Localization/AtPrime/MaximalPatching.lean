/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Finiteness.Defs
public import ReasLib.RingTheory.Localization.AtPrime.Map
public import ReasLib.RingTheory.RingHom.Cokernel.IdealPower

/-!
# Maximal-ideal patching

This module brings together finiteness predicates, maps between prime-complement
localizations, and the predicate that a power of an ideal annihilates the additive
cokernel of a ring homomorphism. The patching setup uses a Noetherian commutative
ring, finitely many distinct maximal ideals, and a ring homomorphism from the
localization at each of those ideals.
-/

@[expose] public section

universe u

namespace RingHom.MaximalPatching

variable {A : Type u} [CommRing A] [hA : IsNoetherianRing A]
variable {r : ℕ} (m : Fin r → Ideal A) [∀ i, (m i).IsMaximal]
variable (hm : Function.Injective m)
variable (B : Fin r → Type u) [∀ i, CommRing (B i)]
variable (φ : ∀ i, Localization.AtPrime (m i) →+* B i)

include hA hm

end RingHom.MaximalPatching

end
