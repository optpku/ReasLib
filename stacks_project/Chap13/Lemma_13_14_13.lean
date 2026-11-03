/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Retracts
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 13.14.13 (05T0)

Assumptions as in Situation 13.14.1: `F` is an exact functor of triangulated categories and `S`
is a saturated multiplicative system compatible with the triangulation.  If `X ⊕ Y` computes
`RF`, then `X` and `Y` compute `RF`; similarly for `LF`.  No Karoubian hypothesis on the target
is involved.  The owners use the strong computation predicates
`Functor.RightDerived.ComputesAt` and `Functor.LeftDerived.ComputesAt`, which retain the
essential-constancy component rather than weak pointwise existence.
-/

open CategoryTheory

/- Lemma 13.14.13 (1)--(4): each summand of a computing binary biproduct computes the same
orientation of the derived value. -/

/- Convenient conjunction forms for downstream applications. -/

/- Consequence: since retracts in a pretriangulated category are biproduct summands, the
computing objects are stable under retracts. -/

