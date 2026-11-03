/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.RingTheory.Ideal.Pointwise
public import ReasLib.RingTheory.Invariant.FixedPoints.Subalgebra

@[expose] public section

universe u v

namespace FixedPoints

variable {R : Type u} {G : Type v}
variable [CommRing R] [Group G] [Finite G] [MulSemiringAction G R]

end FixedPoints
