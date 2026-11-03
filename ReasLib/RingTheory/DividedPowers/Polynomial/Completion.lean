/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.Polynomial
public import ReasLib.RingTheory.AdicCompletion.Nat

@[expose] public section

universe u

namespace DPPolynomial.Completion

variable (p : ℕ) (R : Type u) [CommRing R] (κ : Type u)

/-- Extend each coefficient of a finitely supported variable family to the completion. -/
noncomputable def coefficientLinear : (κ →₀ R) →ₗ[R] κ →₀ AdicCompletion.Nat.ring p R :=
  Finsupp.mapRange.linearMap (Algebra.linearMap R (AdicCompletion.Nat.ring p R))

/-- Extend coefficients of a divided-power polynomial to the completed coefficient ring. -/
noncomputable def coefficientMap :
    DPPolynomial R κ →+* DPPolynomial (AdicCompletion.Nat.ring p R) κ :=
  (DividedPowerAlgebra.map (AdicCompletion.Nat.ring p R) (coefficientLinear p R κ)).toRingHom

end DPPolynomial.Completion
