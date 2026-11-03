/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Noether normalization for polynomial quotients

The declarations here provide the finite polynomial-algebra maps that underlie
the quotient and finite-type forms of Noether normalization.
-/

open MvPolynomial

namespace MvPolynomial.NoetherNormalization

universe u

section

variable {k : Type u} [Field k] {n : ℕ}

end

end MvPolynomial.NoetherNormalization
