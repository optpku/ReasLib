/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs

@[expose] public section

noncomputable section

open MvPolynomial

namespace MvPolynomial.XyEqSeven

/-- The plane equation `X 0 * X 1 - 7` in `ℤ[x, y]`, with `X 0` corresponding to `x`
and `X 1` corresponding to `y`. -/
def relation : MvPolynomial (Fin 2) ℤ :=
  X 0 * X 1 - 7

/-- The coordinate ring `ℤ[x, y] ⧸ (X 0 * X 1 - 7)`. -/
abbrev CoordinateRing : Type :=
  MvPolynomial (Fin 2) ℤ ⧸ Ideal.span {relation}

end MvPolynomial.XyEqSeven
