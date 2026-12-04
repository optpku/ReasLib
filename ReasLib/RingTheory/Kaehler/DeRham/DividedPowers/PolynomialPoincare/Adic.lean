/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Kaehler.DeRham.Connection.Adic
public import ReasLib.RingTheory.Kaehler.DeRham.DividedPowers.PolynomialPoincare
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Tools for adic divided power polynomial de Rham comparisons

This module re-exports the principal-adic completions of divided power polynomial
algebras and the degreewise completed terms for connections. The algebraic
comparison imports provide divided power forms and extension of scalars for
connection coefficients. The homological algebra imports provide quasi-isomorphisms
and short complexes in abelian categories.
-/

@[expose] public section

open CategoryTheory
open DPPolynomial.DeRham
open exteriorPower.form
open scoped TensorProduct

universe u

namespace DPPolynomial.DeRham

section CompletedForms

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable {J : Ideal B} (δ : DividedPowers J) (ι : Type u) (p : ℕ)

end CompletedForms

section CompletedComparison

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable {J : Ideal B} (δ : DividedPowers J) (ι : Type u) (p : ℕ)
variable {M : Type u} [AddCommGroup M] [Module (completedRingB B p) M]

end CompletedComparison

end DPPolynomial.DeRham

end
