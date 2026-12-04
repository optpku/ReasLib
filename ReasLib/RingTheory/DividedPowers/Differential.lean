/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.RingTheory.DividedPowers.Basic
public import ReasLib.RingTheory.DividedPowers.Polynomial
public import ReasLib.RingTheory.Kaehler.DeRham

/-!
# Imports for differentials of divided-power polynomials

This module re-exports divided-power ideals and polynomial algebras with formal
divided powers of their variables. It also re-exports the category of modules
and the algebraic de Rham construction, including relative differential forms
and the differential that makes them a cochain complex.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace DPPolynomial.DeRham

variable (A : Type u) [CommRing A] (ι : Type u)

end DPPolynomial.DeRham
