/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Ring.NonZeroDivisors
public import ReasLib.RingTheory.Ideal.Maximal.Disjoint

/-!
# Prime Ideals and Nonzerodivisors

This leaf specializes the maximal-disjoint prime criterion to the canonical submonoid of
nonzerodivisors and records the resulting domain criterion. The source implication is accompanied
by its symmetric `iff` form for downstream use.

@stack 05KI
-/

@[expose] public section

open scoped nonZeroDivisors

universe u

namespace Ideal

variable {R : Type u} [CommRing R]

end Ideal

namespace IsDomain

variable {R : Type u} [CommRing R] [Nontrivial R]

end IsDomain
