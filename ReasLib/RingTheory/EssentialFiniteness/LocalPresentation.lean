/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.EssentialFiniteness.Basic
public import ReasLib.RingTheory.Spectrum.Maximal.Over
import Mathlib.Tactic.CrossRefAttribute

/-!
# Local presentations of essentially finite type maps

This leaf records polynomial-quotient presentations after localization at a
maximal ideal over the closed point of the base local ring.

@stack 0AUG
-/

@[expose] public section

universe u v

open IsLocalRing

namespace RingHom.EssFiniteType

variable {R : Type u} {S : Type v}
variable [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]

end RingHom.EssFiniteType
