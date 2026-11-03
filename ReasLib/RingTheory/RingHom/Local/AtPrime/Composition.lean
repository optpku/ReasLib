/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.RingHom.Local.AtPrime

/-!
# Composition and injectivity of prime-localized ring maps

This leaf provides the composition-level bridge needed when an essentially
finite type target is presented as a localization of a finite type model.

@stack 0GS6
-/

@[expose] public section

open IsLocalRing

universe u v w

namespace RingHom

variable {A : Type u} {C : Type v} {B : Type w}
variable [CommRing A] [CommRing C] [CommRing B] [IsLocalRing B]

end RingHom
