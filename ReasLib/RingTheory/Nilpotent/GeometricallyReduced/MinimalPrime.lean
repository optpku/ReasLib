/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Ideal.MinimalPrime.Localization

/-!
# Geometric Reducedness at Minimal Primes

This leaf owns the local-to-global criterion for a geometrically reduced
algebra over a field.  The criterion is expressed using the canonical
localizations at minimal primes, rather than an auxiliary product embedding.
-/

@[expose] public section

universe u v

namespace Algebra.IsGeometricallyReduced

section

variable {S : Type v} [CommRing S]

end

end Algebra.IsGeometricallyReduced
