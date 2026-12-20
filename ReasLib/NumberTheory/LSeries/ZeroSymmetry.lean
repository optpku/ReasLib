/-
Source: https://github.com/lsernau/grh-lean
GRH compact, Copyright 2026 Anthropic, PBC. See LICENSES/GRH/NOTICE.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.MulChar.Lemmas
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! General lemmas of algebraic number theory (textbook or folklore).

This file: Symmetry of zeros of Dirichlet L-functions from the functional equation, imprimitive
characters included. -/

open Complex DirichletCharacter CharZero Nat.Prime
variable {N} [NeZero N] (χ : DirichletCharacter ℂ N)

omit [NeZero N] in
/-- For a Dirichlet character χ, a natural number M and Re s ≠ 0, the product of the Euler
factors 1 − χ(p)p^{−s} over the primes p dividing M is not zero. -/
lemma prod_euler_factor_ne_zero {M : ℕ} {s : ℂ} (h0 : s.re ≠ 0) :
    ∏ p ∈ M.primeFactors, (1 - χ p * p ^ (-s)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun p h e ↦ by
  obtain := congr(Real.logb p ‖$(χ.star_apply' p)‖), show χ p = p ^ s by grind [cpow_neg]
  simp_all [norm_natCast_cpow_of_pos, χ.inv_apply_eq_inv', pos, ne_one]

/-- Away from the imaginary axis and the principal pole, changing the modulus
preserves the zeros of a Dirichlet L-function. -/
lemma DirichletCharacter.LFunction_changeLevel_eq_zero_iff {M : ℕ} [NeZero M]
    (f : N ∣ M) {s : ℂ} (h0 : s.re ≠ 0) (hp : χ ≠ 1 ∨ s ≠ 1) :
    LFunction (changeLevel f χ) s = 0 ↔ LFunction χ s = 0 := by
  rw [LFunction_changeLevel f χ hp, mul_eq_zero, or_iff_left (prod_euler_factor_ne_zero χ h0)]

omit [NeZero N] in
/-- Changing the modulus preserves parity and hence the archimedean factor. -/
lemma DirichletCharacter.gammaFactor_changeLevel {M : ℕ}
    (f : N ∣ M) (s : ℂ) : (changeLevel f χ).gammaFactor s = χ.gammaFactor s := by
  have ht := χ.changeLevel_eq_cast_of_dvd' f (a := -1) ⟨-1, 0, by ring⟩
  simp at ht
  by_cases hsign : χ (-1) = 1 <;> simp [gammaFactor, DirichletCharacter.Even, ht, hsign]

/-- Every complex Dirichlet character χ mod N, with N ≥ 1, is induced by a primitive character ψ
mod M for some divisor M ≥ 1 of N. -/
lemma exists_isPrimitive_changeLevel_eq : ∃ M f ψ, NeZero M ∧ IsPrimitive ψ ∧
  changeLevel (f : M ∣ N) ψ = χ := ⟨_,
  _, _, ⟨χ.conductor_ne_zero⟩, χ.primitiveCharacter_isPrimitive, χ.changeLevel_primitiveCharacter⟩

/-- Symmetry of the zeros: if L(s, χ) = 0, re s ≠ 0 and s ≠ 1, then either s is a pole of the
gamma factor of χ (where Mathlib gives it the value 0), or L(1 − s, χ⁻¹) = 0. -/
lemma LFunction_one_sub_eq_zero s (h0 : s.re ≠ 0) (h1 : s ≠ 1)
    (hs : LFunction χ s = 0) : χ.gammaFactor s = 0 ∨ LFunction χ⁻¹ (1 - s) = 0 := by
  obtain ⟨M, f, ψ, _, h, rfl⟩ := exists_isPrimitive_changeLevel_eq χ
  have es : s ≠ 0 := fun e ↦ h0 (by rw [e]; rfl)
  have hz := (ψ.LFunction_changeLevel_eq_zero_iff f h0 (.inr h1)).mp hs
  rw [ψ.gammaFactor_changeLevel f]
  rw [LFunction_eq_completed_div_gammaFactor ψ s (.inl es)] at hz
  rcases div_eq_zero_iff.mp hz with e | e
  · right
    rw [← map_inv, LFunction_changeLevel f ψ⁻¹ (.inr (by simpa using es)),
      LFunction_eq_completed_div_gammaFactor _ _ (.inl (sub_ne_zero.mpr (Ne.symm h1))),
      IsPrimitive.completedLFunction_one_sub (ψ.conductor_inv.trans h)]
    simp [e]
  · exact Or.inl e
