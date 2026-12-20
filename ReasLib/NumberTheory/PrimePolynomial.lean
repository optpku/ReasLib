/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Prime-indexed polynomial specializations

This file constructs the reduction of a bivariate integer polynomial after substituting
the second variable by a prime-indexed power of the first variable.
-/

@[expose]
public section

noncomputable section

open Polynomial
open scoped Polynomial Polynomial.Bivariate

namespace Polynomial

/-- The reduction `f_p` of a bivariate integer polynomial `f : ℤ[X][Y]`: substitute
`Y` by `X ^ p`, then reduce coefficients along `Int.castRingHom (ZMod p)`. -/
def evalXPowMod (p : ℕ) (f : ℤ[X][Y]) : (ZMod p)[X] :=
  (eval (X ^ p) f).map (Int.castRingHom (ZMod p))

/-- The bivariate polynomial `Y ^ 2 + Y + 1` in `ℤ[X][Y]`. -/
def thirdCyclotomicY : ℤ[X][Y] :=
  Y ^ 2 + Y + 1

end Polynomial
