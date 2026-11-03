/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.RingTheory.PolynomialAlgebra
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Geometric reducedness of polynomial algebras

The polynomial closure of geometric reducedness is intrinsic to the
`Algebra.IsGeometricallyReduced` predicate.  The statement is made over an
arbitrary commutative base ring; the field-only tensor-product criterion is a
consumer-specific specialization and is not part of this owner.

@stack 04KN
-/

@[expose] public section

universe u v

namespace Algebra.IsGeometricallyReduced

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

end Algebra.IsGeometricallyReduced
