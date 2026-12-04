/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DualNumberPair
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Algebraic tools for presentations of dual-number pairs

This module re-exports the algebra of two square-zero directions, including its
projections onto the ordinary dual numbers. It also brings together multivariate
polynomial evaluation, quotients by ideals, and arithmetic modulo an integer.
-/

@[expose] public section

noncomputable section

open DualNumberPair MvPolynomial
open scoped DualNumberPair

namespace DualNumberPair

end DualNumberPair
