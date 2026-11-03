/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Node.Different
import StacksCheckRecall

universe u

open NodeCoordinateRing

/- In arbitrary characteristic, the criterion is equality of the exponent images in `k`.
Equality of the natural exponents follows under `CharZero k`. -/

/- Example 49.14.4 -/

/- Example 49.14.4 (1): the localized nodal power map is finite. -/
@[stacks 0BWP] #check
  (NodeCoordinateRing.localizedPowerMap_finite :
    ∀ (k : Type u) [Field k] (n m : ℕ+),
      IsUnit (((n : ℕ) : k)) → IsUnit (((m : ℕ) : k)) →
        RingHom.Finite (localizedPowerMap k n m))

/- Example 49.14.4 (2): the localized nodal power map is étale. -/

/- Example 49.14.4 (3): the denominator-cleared trace of `1` is the weighted sum of the two coordinates. -/

/- Example 49.14.4 (4): traces of powers of the first coordinate vanish below the first exponent. -/

/- Example 49.14.4 (5): traces of powers of the second coordinate vanish below the second exponent. -/

/- Example 49.14.4 (6): in characteristic zero, the trace-extension criterion is equality of the natural exponents. -/

/- Example 49.14.4 (7): equal exponent images give the unit complementary submodule. -/

/- Example 49.14.4 (8): equal exponent images give the unit Dedekind different. -/

/- Example 49.14.4 (9): equal exponent images give the unit target-ring ideal. -/

/- Example 49.14.4 (10): a common exponent greater than one is nonflat. -/

/- Example 49.14.4 (11): a common exponent greater than one is non-unramified. -/

/- The finite-affine trace-lift formulation of the generalized different criterion. -/

/- The trace lift generates the finite-affine dual in the unit-different case. -/

/- The same common-exponent counterexample is also non-étale. -/

