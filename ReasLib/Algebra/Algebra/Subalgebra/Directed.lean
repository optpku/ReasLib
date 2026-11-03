/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Directed
public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Directed families of subalgebras from finite covers

This leaf turns finite-subset covers by finitely generated subalgebras into a
canonical directed subtype family.  It is independent of the property carried
by the stages, so geometric applications depend on this layer rather than
recreating choice-based finset-indexed families.

@stack 07BV
-/

@[expose] public section

namespace Subalgebra

universe u v

variable {R : Type u} {A : Type v} [CommSemiring R] [Semiring A] [Algebra R A]

end Subalgebra
