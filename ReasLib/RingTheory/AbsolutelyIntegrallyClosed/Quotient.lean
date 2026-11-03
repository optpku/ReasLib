/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import ReasLib.RingTheory.AbsolutelyIntegrallyClosed

@[expose] public section

/-!
# Quotients of absolutely integrally closed rings

@stack 0DCN
-/

universe u

namespace IsAbsolutelyIntegrallyClosed

variable {A : Type u} [CommRing A]

-- Proof strategy: lift the quotient polynomial with
-- `Polynomial.lifts_and_natDegree_eq_and_monic`, split the monic lift via
-- `IsAbsolutelyIntegrallyClosed.splits`, and map the factorization through `Ideal.Quotient.mk`.

end IsAbsolutelyIntegrallyClosed
