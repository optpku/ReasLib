/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.RingTheory.TensorProduct.Free
public import ReasLib.Algebra.Category.ModuleCat.ExteriorPower.ShortExact
public import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.Local
public import ReasLib.RingTheory.Kaehler.AbsoluteTransitivity
public import ReasLib.RingTheory.Kaehler.Quotient

/-!
# Determinant Comparison for Square Polynomial Quotients

This module constructs the conormal basis and determinant comparison maps for a
quasi-finite quotient of an `n`-variable polynomial algebra by `n` displayed
relations.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.ShortComplex.ShortExact
open scoped KaehlerDifferential Module.Determinant TensorProduct

noncomputable section

universe u

namespace Algebra.PolynomialQuotientDifferentials

variable (A : Type u) [CommRing A] (n : ℕ)
variable (f : Fin n → MvPolynomial (Fin n) A)

end Algebra.PolynomialQuotientDifferentials
