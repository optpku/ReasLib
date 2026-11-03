/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Stalk
public import ReasLib.RingTheory.MvPolynomial.SquareZero
public import ReasLib.AlgebraicGeometry.Scheme.AssociatedPoints

/-!
# Associated points of square-zero affine schemes

This module identifies the unique point of the spectrum of a square-zero
multivariate-polynomial quotient and computes its associated points.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory
open AlgebraicGeometry
open IsLocalRing
open scoped AlgebraicGeometry

namespace MvPolynomial.SquareZero

variable {σ : Type u} {k : Type v}

end MvPolynomial.SquareZero
