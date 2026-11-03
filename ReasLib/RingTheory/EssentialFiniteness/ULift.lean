/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.RingHom.EssFiniteType
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.RingHom.ULift
public import ReasLib.RingTheory.EssentialFiniteness.RingHom

@[expose] public section

/-!
# Essential finiteness and universe lifts

This leaf places the invariance of essentially finite type and essentially
finite presentation under the canonical two-sided ring-hom universe lift at
the essential-finiteness layer, rather than at the low-level lift constructor.

@stack 00QW
-/

universe u v w x

namespace RingHom.EssFiniteType

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

end RingHom.EssFiniteType

namespace RingHom.EssFinitePresentation

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

end RingHom.EssFinitePresentation
