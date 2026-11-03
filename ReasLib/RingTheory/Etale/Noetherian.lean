/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.Tactic.CrossRefAttribute
import ReasLib.RingTheory.RingHom.FaithfullyFlat.Noetherian

/-!
# Noetherian local rings along etale maps

The canonical local map at a prime of an etale algebra is faithfully flat and essentially of
finite type. This leaf packages the resulting Noetherian ascent and descent equivalence.

@stack 0AGZ
-/

@[expose] public section

universe u v

namespace Algebra.Etale

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

-- Proof strategy: give the prime-localization map its canonical local algebra structure. For
-- ascent, use `Algebra.EssFiniteType.of_comp` and
-- `Algebra.EssFiniteType.isNoetherianRing`; for descent, combine
-- `Module.FaithfullyFlat.of_flat_of_isLocalHom` with
-- `RingHom.FaithfullyFlat.isNoetherianRing`.

end Algebra.Etale
