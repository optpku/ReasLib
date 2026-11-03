/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AbsolutelyIntegrallyClosed
public import ReasLib.RingTheory.Henselian.PairCriteria
public import ReasLib.RingTheory.Jacobson.Idempotent
import Mathlib.Tactic.CrossRefAttribute

/-!
# Henselian ideals in absolutely integrally closed rings

@stack 0DCT

For an absolutely integrally closed ring, the henselian condition is detected by the Jacobson
condition and reduction of idempotents.
-/

@[expose] public section

universe u

namespace Ideal

variable {A : Type u} [CommRing A] [IsAbsolutelyIntegrallyClosed A]

end Ideal
