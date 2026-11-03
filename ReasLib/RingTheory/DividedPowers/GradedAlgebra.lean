/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.DirectSum.NonnegGradedAlgebra
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.RingTheory.DividedPowers.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Divided powers on nonnegatively graded algebras

This file adds the source-specific divided-power structure carried by the positive even part of a
strictly graded-commutative nonnegative algebra. The parity decomposition and all multiplication
maps are owned by `NonnegGradedAlgebra`; this leaf contains only divided-power data and laws.

The coefficients use the canonical Mathlib forms `Nat.choose` and `Nat.uniformBell`, matching the
corresponding fields of `DividedPowers` on an ordinary commutative ideal.
-/

@[expose] public section

open scoped BigOperators DirectSum

universe u v

namespace NonnegGradedAlgebra

variable {R : Type u} [CommRing R]
variable {A : NonnegGradedAlgebra.{u, v} R}

namespace DividedPowers

end DividedPowers

end NonnegGradedAlgebra
