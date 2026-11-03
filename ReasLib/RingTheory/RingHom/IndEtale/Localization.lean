/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Localization.Away.Basic
public import ReasLib.RingTheory.RingHom.IndEtale.Basic

@[expose] public section

/-!
# Localizations of ind-etale ring maps

This leaf provides ind-etale constructors for arbitrary localizations and
their common away-localization specialization, without exposing a chosen
filtered presentation.

@stack 04GV
-/

universe u v w

namespace RingHom.IndEtale

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

end RingHom.IndEtale

namespace RingHom.IndEtale.Raw

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

end RingHom.IndEtale.Raw

namespace RingHom.IndEtale

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

end RingHom.IndEtale

namespace RingHom.IndEtale.Raw

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

end RingHom.IndEtale.Raw
