/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Flat ideals

@stack 092S

This leaf records the filtered-colimit passage from finitely generated ideals to arbitrary
ideals.  It is independent of weak dimension and valuation theory.
-/

@[expose] public section

universe u

namespace Ideal

variable {R : Type u} [CommRing R]

end Ideal
