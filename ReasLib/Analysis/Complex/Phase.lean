module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Star.Unitary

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
    rw [Unitary.mem_iff_star_mul_self, phaseFactor, if_neg hz]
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
    rw [phaseFactor, if_neg hz, div_mul_cancel₀ _ hnorm]

end Complex
