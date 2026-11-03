/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Algebraic.StronglyTranscendental
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Coefficient criteria for strong transcendence

Mathlib's `IsStronglyTranscendental` is the canonical predicate.  This leaf
exposes the coefficientwise form used in commutative-algebra arguments while
keeping the polynomial relation itself as the primitive statement.

@stack 00Q0
-/

open Polynomial

universe u v

namespace IsStronglyTranscendental

variable {R : Type u} {S : Type v}
variable [CommRing R] [CommRing S] [Algebra R S]

/- Proof strategy: apply `Polynomial.ext_iff` to the defining relation
`p.map (algebraMap R S) * C u = 0`, then use `coeff_mul_C` and `coeff_map`. -/

/- Proof strategy: use the forward direction of `iff_mul_coeff_eq_zero`. -/

/- Proof strategy: reconstruct the defining polynomial equality with
`Polynomial.ext` and the coefficient formula for `p.map _ * C u`. -/

end IsStronglyTranscendental
