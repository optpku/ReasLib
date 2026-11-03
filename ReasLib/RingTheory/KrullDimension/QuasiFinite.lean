/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.KrullDimension.Fiber

@[expose] public section

/-!
# Local Krull dimension for quasi-finite maps

The owner is `Algebra.QuasiFiniteAt`: quasi-finiteness at a target prime first
controls prime height, and for finite-type maps it consequently controls the
Krull dimension of the corresponding local ring.

@stack 00QF
@stack 00PL
-/

universe u v

namespace Algebra.QuasiFiniteAt

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

end Algebra.QuasiFiniteAt

namespace Algebra.QuasiFinite

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

end Algebra.QuasiFinite
