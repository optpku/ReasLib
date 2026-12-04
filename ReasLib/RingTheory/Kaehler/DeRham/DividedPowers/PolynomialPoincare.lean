/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Kaehler.DeRham.DividedPowers.Calculus
public import ReasLib.RingTheory.Kaehler.DeRham.Connection.BaseChange
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.Abelian

/-!
# Divided power polynomial forms and homological algebra

This module re-exports the calculus of relative divided power forms for
polynomial algebras and scalar extension for connection coefficients. It also
makes available quasi-isomorphisms of complexes, the abelian category of
additive commutative groups, and short-complex constructions in abelian
categories.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

universe u

namespace DPPolynomial.DeRham

section AlgebraicComparison

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable {J : Ideal B} (δ : DividedPowers J) (ι : Type u)
variable {M : Type u} [AddCommGroup M] [Module B M]

end AlgebraicComparison

end DPPolynomial.DeRham

end
