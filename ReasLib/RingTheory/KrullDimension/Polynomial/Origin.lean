/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import ReasLib.RingTheory.MvPolynomial.Origin

/-!
# Origin ideals and Krull dimension

This module re-exports the construction of the origin ideal in a multivariate
polynomial ring, obtained by contracting an ideal of the coefficient ring along
the constant-coefficient map. It also exposes ideal height, Noetherian ring
definitions, and finite cardinal arithmetic for dimension arguments.
-/

@[expose] public section

universe u v

namespace MvPolynomial

variable {R : Type u} [CommRing R]

end MvPolynomial
