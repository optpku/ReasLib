/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Complex.Basic

/-!
# Quadratic decay on vertical lines

Absolute integrability away from the imaginary axis and a height-only
estimate for the upper tail. The latter also holds on the imaginary axis.
-/

public section
open MeasureTheory Set Filter

namespace Complex

/-- The reciprocal squared norm is integrable on every vertical line avoiding zero. -/
theorem integrable_inv_norm_sq_vertical {x : ℝ} (hx : x ≠ 0) :
    Integrable (fun t : ℝ ↦ (‖x + t * I‖ ^ 2)⁻¹) := by
  simp_rw [← normSq_eq_norm_sq, normSq_add_mul_I]
  apply (integrable_comp_mul_left_iff _ hx).mp
  have hscale : (fun t : ℝ ↦ (x ^ 2 + (x * t) ^ 2)⁻¹) =
      fun t ↦ (1 / x ^ 2) * (1 + t ^ 2)⁻¹ := by
    ext t
    field_simp
  rw [hscale]
  exact integrable_inv_one_add_sq.const_mul _

/-- A quadratic bound on the part of the line above height `T` costs `K / T`. -/
theorem norm_integral_Ici_vertical_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} {x K T : ℝ} (hK : 0 ≤ K) (hT : 0 < T)
    (hf : ∀ t ∈ Ici T, ‖f (x + t * I)‖ ≤ K * (‖x + t * I‖ ^ 2)⁻¹) :
    ‖∫ t in Ici T, f (x + t * I)‖ ≤ K / T := by
  rw [integral_Ici_eq_integral_Ioi]
  have hi := integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) hT
  refine (norm_integral_le_of_norm_le (hi.const_mul K) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht₀ : 0 < t := hT.trans ht
    refine (hf t (mem_Ici.mpr (le_of_lt ht))).trans (mul_le_mul_of_nonneg_left ?_ hK)
    rw [← normSq_eq_norm_sq, normSq_add_mul_I, Real.rpow_neg ht₀.le, Real.rpow_two]
    exact (inv_le_inv₀ (by positivity) (by positivity)).2 (le_add_of_nonneg_left (sq_nonneg x))
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hT]
    norm_num [Real.rpow_neg_one, div_eq_mul_inv]

end Complex
