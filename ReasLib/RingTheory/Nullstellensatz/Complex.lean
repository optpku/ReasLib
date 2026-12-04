/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Basic.Complex.Basic

/-!
# Imports for the Nullstellensatz and complex numbers

This module re-exports the basic field theory of the complex numbers and
Mathlib's multivariate Nullstellensatz. For finitely many variables, the latter
identifies the vanishing ideal of the common zero locus in an algebraically
closed extension with the radical of the original ideal.
-/

@[expose] public section

open MvPolynomial

namespace MvPolynomial

end MvPolynomial
