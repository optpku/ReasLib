/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Finsupp.Defs
public import ReasLib.RingTheory.DividedPowers.Polynomial

/-!
# Finite sums of divided-power monomials

The map `DPPolynomial.Finite.ofSupport` sends a finitely supported family of
coefficients over `B` to the corresponding one-variable divided-power
polynomial. It takes the basis vector in degree `m` to the `m`th divided power
of the variable and extends `B`-linearly.
-/

@[expose] public section

universe u

namespace DPPolynomial.Finite

variable {B : Type u} [CommRing B]

/-- Expansion of a finitely supported family of coefficients as a linear combination of
the one-variable divided-power monomials `dp m 0`. -/
noncomputable def ofSupport : (ℕ →₀ B) →ₗ[B] Ring B 1 :=
  Finsupp.linearCombination B fun m ↦ DPPolynomial.dp B m (0 : Fin 1)

end DPPolynomial.Finite
