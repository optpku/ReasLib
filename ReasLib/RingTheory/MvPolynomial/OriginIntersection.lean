/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Plane curves through the origin

This module defines the polynomials `originCurveF` and `originCurveG` over a
commutative coefficient ring. Their equations are
`x^3 + x^2 * y^2 + y^100 = 0` and `y^3 - x^999 = 0`, respectively. Both vanish
at the origin, giving a pair of plane curves for studying local intersection there.
-/

@[expose] public section

noncomputable section

universe u

namespace MvPolynomial

/-- The polynomial `X 0 ^ 3 + X 0 ^ 2 * X 1 ^ 2 + X 1 ^ 100` in `k[X 0, X 1]`. -/
def originCurveF (k : Type u) [CommRing k] : MvPolynomial (Fin 2) k :=
  X 0 ^ 3 + X 0 ^ 2 * X 1 ^ 2 + X 1 ^ 100

/-- The polynomial `X 1 ^ 3 - X 0 ^ 999` in `k[X 0, X 1]`. -/
def originCurveG (k : Type u) [CommRing k] : MvPolynomial (Fin 2) k :=
  X 1 ^ 3 - X 0 ^ 999

end MvPolynomial
