/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Jacobson.Ring

/-!
# Maximal ideals in multivariate polynomial rings

This module re-exports the basic theory of multivariate polynomials and finite types,
together with Mathlib's theory of ideals lying over other ideals, residue fields at
prime ideals, and Jacobson rings. These imports include the Jacobson property for
polynomial rings in finitely many variables over a Jacobson ring.
-/

@[expose] public section

namespace MvPolynomial

end MvPolynomial
