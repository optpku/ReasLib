/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, the contributors to this file, Zichen Wang, Wanli Ma
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Complex phase factors and periodicity

The phase factor is `z / ‖z‖` away from zero and `1` at zero. It is unitary
and recovers `z` when multiplied by the modulus. If `u ≠ 0` and
`exp (i u x) = exp (i θ)`, then `x` lies in the affine integer lattice with
offset `θ / u` and step `2π / u`.
-/

@[expose] public section

open scoped ComplexConjugate

namespace Complex

/-- The scalar phase splits a complex number into phase times modulus, with phase `1` at zero. -/
noncomputable def phaseFactor (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / ‖z‖

/-- The phase of a complex number belongs to the scalar unitary group. -/
theorem phaseFactor_mem_unitary (z : ℂ) :
    phaseFactor z ∈ unitary ℂ := by
  by_cases hz : z = 0
  · -- In the zero case the phase factor is `1`, which is unitary.
    simp [phaseFactor, hz]
  · -- In the nonzero case `phaseFactor z = z / ‖z‖`, so the norm factors cancel.
    have hnorm : (‖z‖ : ℂ) ≠ 0 := by
      exact_mod_cast (norm_ne_zero_iff.mpr hz)
    rw [Unitary.mem_iff_star_mul_self, phaseFactor, ite_eq_right hz]
    change conj (z / (‖z‖ : ℂ)) * (z / (‖z‖ : ℂ)) = 1
    rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, Complex.conj_mul', pow_two,
      div_self (mul_ne_zero hnorm hnorm)]

/-- Multiplying the phase of a complex number by its modulus recovers the number. -/
theorem phaseFactor_mul_norm (z : ℂ) :
    phaseFactor z * ‖z‖ = z := by
  by_cases hz : z = 0
  · -- The zero branch reduces to `1 * 0 = 0`.
    simp [phaseFactor, hz]
  · -- In the nonzero branch the denominator `‖z‖` cancels against the modulus factor.
    have hnorm : (‖z‖ : ℂ) ≠ 0 := by
      exact_mod_cast (norm_ne_zero_iff.mpr hz)
    rw [phaseFactor, ite_eq_right hz, div_mul_cancel₀ _ hnorm]

/-- The scalar phase of every complex number has norm one. -/
lemma phaseFactor_norm (z : ℂ) : ‖phaseFactor z‖ = 1 := by
  by_cases h : z = 0
  · simp [phaseFactor, h]
  · have hnR : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr h
    simp [phaseFactor, h, hnR]

/-- The scalar phase times the conjugate of the original number is its modulus. -/
lemma phaseFactor_mul_star (z : ℂ) : phaseFactor z * star z = (‖z‖ : ℂ) := by
  by_cases h : z = 0
  · simp [phaseFactor, h]
  · have hnR : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr h
    have hnC : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hnR
    calc
      phaseFactor z * star z = (z / (‖z‖ : ℂ)) * star z := by simp [phaseFactor, h]
      _ = (z * star z) / (‖z‖ : ℂ) := by ring
      _ = ((‖z‖ : ℂ) ^ 2) / (‖z‖ : ℂ) := by
        rw [show z * star z = (‖z‖ : ℂ) ^ 2 by
          simpa [Complex.star_def] using Complex.mul_conj' z]
      _ = (‖z‖ : ℂ) := by field_simp [hnC]

/-- The conjugate phase times the original complex number is its modulus. -/
lemma star_phaseFactor_mul (z : ℂ) : star (phaseFactor z) * z = (‖z‖ : ℂ) := by
  simpa using congrArg star (phaseFactor_mul_star z)

/-- The conjugate phase times the phase itself is one. -/
lemma star_phaseFactor_mul_self (z : ℂ) : star (phaseFactor z) * phaseFactor z = 1 :=
  Unitary.star_mul_self_of_mem (phaseFactor_mem_unitary z)

/-- If `u ≠ 0` and the phases of `u * x` and `θ` agree, then `x` lies in the affine
integer lattice with offset `θ / u` and spacing `2 * π / u`. -/
lemma mem_affineIntLattice_of_exp_eq_phase {u x θ : ℝ} (hu : u ≠ 0)
    (h : Complex.exp (u * x * Complex.I) = Complex.exp (θ * Complex.I)) :
    x ∈ Set.range fun n : ℤ ↦ θ / u + (n : ℝ) * (2 * Real.pi / u) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  -- Taking imaginary parts isolates the real phase relation.
  have him : u * x = θ + (n : ℝ) * (2 * Real.pi) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using congrArg Complex.im hn
  refine ⟨n, ?_⟩
  calc
    θ / u + (n : ℝ) * (2 * Real.pi / u) = (θ + (n : ℝ) * (2 * Real.pi)) / u := by
      rw [add_div, mul_div_assoc (n : ℝ)]
    _ = x := (eq_div_iff hu).2 ((mul_comm x u).trans him) |>.symm

end Complex
