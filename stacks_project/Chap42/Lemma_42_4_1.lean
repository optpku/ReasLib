/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Localization.AtPrime.MaximalPatching
import StacksCheckRecall

@[expose] public section

universe u

variable {A : Type u} [CommRing A] [hA : IsNoetherianRing A]
variable {r : ℕ} (m : Fin r → Ideal A) [∀ i, (m i).IsMaximal]
variable (hm : Function.Injective m)
variable (B : Fin r → Type u) [∀ i, CommRing (B i)]
variable (φ : ∀ i, Localization.AtPrime (m i) →+* B i)

/- Lemma 42.4.1: ring maps from the localizations at a finite family of pairwise distinct
maximal ideals, with kernels and additive cokernels annihilated by powers of the corresponding
extended ideals, patch to a global ring map with the same properties for the intersection. -/

end
