/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Finiteness.Defs
public import ReasLib.RingTheory.Localization.AtPrime.Map
public import ReasLib.RingTheory.RingHom.Cokernel.IdealPower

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
