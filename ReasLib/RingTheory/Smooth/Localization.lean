/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Localization of Smooth Ring Homomorphisms

@stack 00T3
@stack 00T7

These ring-hom theorems are the intrinsic localization API for smoothness.
The algebra-facing corollaries retain the common `algebraMap` spelling without
requiring consumers to reconstruct a ring-hom smoothness witness.
-/

universe u v w

namespace RingHom.Smooth

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

end RingHom.Smooth

namespace Algebra.Smooth

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

end Algebra.Smooth

namespace Algebra.IsStandardSmooth

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

variable {Rf : Type w} [CommRing Rf] [Algebra R Rf] [Algebra Rf S]
variable [IsScalarTower R Rf S]

end Algebra.IsStandardSmooth
