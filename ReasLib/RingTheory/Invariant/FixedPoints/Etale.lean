/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.RingTheory.Ideal.Pointwise
public import ReasLib.RingTheory.Invariant.FixedPoints.Subalgebra

/-!
# Étale loci, ideal actions, and fixed subalgebras

This module re-exports the étale locus of an algebra, where localization at a prime is
formally étale over the base. It also re-exports pointwise actions on ideals and the invariant
algebra structure of a ring over the subalgebra fixed by a group action.
-/

@[expose] public section

universe u v

namespace FixedPoints

variable {R : Type u} {G : Type v}
variable [CommRing R] [Group G] [Finite G] [MulSemiringAction G R]

end FixedPoints
