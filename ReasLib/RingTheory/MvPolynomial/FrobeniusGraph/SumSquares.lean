/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.MvPolynomial.FrobeniusGraph
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Irreducible.Defs
public import Mathlib.Algebra.MvPolynomial.Variables

/-!
# Sum of squares on the Frobenius graph

The polynomial `sumSquares` is `x^2 + y^2 + u^2 + v^2` over the integers.
For prime `p`, reducing modulo `p` and substituting `u = x^p` and `v = y^p`
gives `s + s^p` for `s = x^2 + y^2), by the Frobenius identity. The
definitions `sumSquaresFactorLeft` and `sumSquaresFactorRight` give the
factors `s` and `s^(p - 1) + 1`.
-/

@[expose] public section

noncomputable section

namespace MvPolynomial.FrobeniusGraph

/-- The sum of the squares of the four source coordinates. -/
def sumSquares : MvPolynomial Coord ℤ :=
  X .x ^ 2 + X .y ^ 2 + X .u ^ 2 + X .v ^ 2

/-- The first factor in the Frobenius-graph specialization of `sumSquares`. -/
def sumSquaresFactorLeft (p : ℕ) : MvPolynomial (Fin 2) (ZMod p) :=
  X (0 : Fin 2) ^ 2 + X (1 : Fin 2) ^ 2

/-- The second factor in the Frobenius-graph specialization of `sumSquares`. -/
def sumSquaresFactorRight (p : ℕ) : MvPolynomial (Fin 2) (ZMod p) :=
  sumSquaresFactorLeft p ^ (p - 1) + 1

end MvPolynomial.FrobeniusGraph
