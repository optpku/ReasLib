/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.NumericalType
public import ReasLib.AlgebraicGeometry.NumericalType.Equivalence
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Ring.Int.Parity

/-!
# Genus of a numerical type

The integer-valued genus starts with one plus the sum of the component genera
minus one, each weighted by the product of its component's multiplicity and weight.
The formula subtracts half the sum of the diagonal intersection entries weighted
by their multiplicities.
-/

@[expose] public section

open scoped BigOperators

namespace NumericalType

/-- The genus of a numerical type, computed as an integer using the even total
diagonal contribution. -/
public def genus (T : NumericalType) : ℤ :=
  1 + ∑ i, (T.multiplicity i : ℤ) * (T.weight i : ℤ) *
      ((T.componentGenus i : ℤ) - 1) -
    (∑ i, (T.multiplicity i : ℤ) * T.intersection i i) / 2

namespace IsRelabeling

end IsRelabeling

end NumericalType
