/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The valuation of nonzero elements of a valuation ring

@stack 00IF

This leaf restricts the canonical fraction-field valuation of a valuation
ring to its nonzero elements.  The codomain is the unit group of the value
monoid, matching the source's multiplicative value group.
-/

@[expose] public section

universe u

open Valuation

namespace ValuationRing

variable (A : Type u) [CommRing A] [IsDomain A] [ValuationRing A]

/-- The canonical valuation of a nonzero element of a valuation ring, valued
in the unit group of its fraction-field value monoid. -/
@[stacks 00IF "nonzero valuation"]
noncomputable def nonzeroValuation (a : {a : A // a ≠ 0}) :
    (ValueGroup A (FractionRing A))ˣ :=
  Units.mk0
    (valuation A (FractionRing A) (algebraMap A (FractionRing A) (a : A)))
    ((Valuation.ne_zero_iff (valuation A (FractionRing A))).2
      ((map_ne_zero_iff (algebraMap A (FractionRing A))
        (IsFractionRing.injective A (FractionRing A))).2 a.2))

end ValuationRing
