/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.MvPolynomial.SquareZero.Noetherian
public import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Square-zero polynomial quotients and Noetherian schemes

This module collects the square-zero multivariable polynomial construction
and the ring-theoretic tools for Krull dimension zero and Noetherian spectra.
It also exports Mathlib's theory of Noetherian schemes.
-/

@[expose] public section

universe u v

open AlgebraicGeometry

namespace MvPolynomial.SquareZero

variable {σ : Type u} {k : Type v} [Field k]

end MvPolynomial.SquareZero
