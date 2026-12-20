/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Integral.Countable
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Resolvents of exponential series

For a discrete spectral expansion, one summability condition on the
resolvent justifies the Laplace transform at a given parameter. The
exponents and the weights can both be complex. No common bound on the
series at time zero is required.
-/

public section
noncomputable section

open Set MeasureTheory Complex

namespace LaplaceTransform

variable {ι : Type*} [Countable ι]

/-- Integrate a discrete spectral expansion at a parameter where the
resolvent of its absolute majorant is summable. -/
theorem integral_exp_series {m z : ι → ℂ} {s : ℂ} {F : ℝ → ℂ}
    (hz : ∀ i, 0 < (s + z i).re) (hs : Summable fun i ↦ ‖m i‖ / (s + z i).re)
    (hf : ∀ t : ℝ, 0 < t → HasSum (fun i ↦ m i * cexp (-z i * t)) (F t)) :
    IntegrableOn (fun t : ℝ ↦ cexp (-s * t) * F t) (Ioi 0) ∧
    HasSum (fun i ↦ m i / (s + z i)) (∫ t : ℝ in Ioi 0, cexp (-s * t) * F t) := by
  let f (i : ι) (t : ℝ) := m i * cexp (-(s + z i) * t)
  let g (i : ι) (t : ℝ) := ‖m i‖ * Real.exp (-(s + z i).re * t)
  have hneg (i : ι) : (-(s + z i)).re < 0 := by rw [neg_re]; exact neg_neg_of_pos (hz i)
  have hi (i : ι) : IntegrableOn (f i) (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi (hneg i) 0).const_mul (m i)
  have hn (i : ι) (t : ℝ) : ‖f i t‖ = g i t := by
    simp [f, g, norm_exp]
  have hg (i : ι) : (∫ t in Ioi 0, g i t) = ‖m i‖ / (s + z i).re := by
    unfold g
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos (hz i))]
    rw [mul_zero, Real.exp_zero, neg_div_neg_eq, mul_one_div]
  have hm := fun i ↦ (hi i).aestronglyMeasurable
  have he := lintegral_tsum_enorm_lt_top_of_dominated (g := g) hm
    (fun i ↦ (integrableOn_exp_mul_Ioi (neg_neg_of_pos (hz i)) 0).const_mul ‖m i‖)
    (by simpa only [hg] using hs) (fun i ↦ Filter.Eventually.of_forall fun t ↦ (hn i t).le)
  obtain ⟨hi', h⟩ := integrable_tsum_and_hasSum_integral hm he
  have hu : (fun t ↦ ∑' i, f i t) =ᵐ[volume.restrict (Ioi 0)]
      (fun t : ℝ ↦ cexp (-s * t) * F t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    refine HasSum.tsum_eq (((hf t ht).mul_left _).congr_fun fun i ↦ ?_)
    unfold f
    rw [mul_left_comm, ← Complex.exp_add, neg_add, add_mul]
  refine ⟨hi'.congr hu, ?_⟩
  rw [← integral_congr_ae hu]
  refine h.congr_fun fun i ↦ ?_
  unfold f
  rw [integral_const_mul, integral_exp_mul_complex_Ioi (hneg i)]
  rw [ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, mul_one_div]

/-- A real trace can admit a complex spectral expansion. Reality of
the sum is sufficient to recover its ordinary real Laplace integral. -/
theorem integral_exp_series_real {m : ι → ℝ} {z : ι → ℂ} {s : ℝ} {F : ℝ → ℝ}
    (hm : ∀ i, 0 ≤ m i) (hz : ∀ i, 0 < s + (z i).re)
    (hs : Summable fun i ↦ m i / (s + (z i).re))
    (hf : ∀ t : ℝ, 0 < t → HasSum (fun i ↦ (m i : ℂ) * cexp (-z i * t)) (F t : ℂ)) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * F t) (Ioi 0) ∧
    HasSum (fun i ↦ (m i : ℂ) / (s + z i))
      ((∫ t : ℝ in Ioi 0, Real.exp (-s * t) * F t : ℝ) : ℂ) := by
  have hd (i : ι) : 0 < ((s : ℂ) + z i).re := by simpa only [add_re, ofReal_re] using hz i
  have hs' : Summable (fun i ↦ ‖(m i : ℂ)‖ / ((s : ℂ) + z i).re) := by
    simpa only [norm_real, Real.norm_eq_abs, abs_of_nonneg (hm _), add_re, ofReal_re] using hs
  have h := integral_exp_series (F := fun t ↦ (F t : ℂ)) hd hs' hf
  have he (t : ℝ) : cexp (-(s : ℂ) * t) * (F t : ℂ) =
      ((Real.exp (-s * t) * F t : ℝ) : ℂ) := by push_cast; rfl
  simp only [he] at h
  refine ⟨?_, ?_⟩
  · exact h.1.re
  · have heq : (∫ t : ℝ in Ioi 0, ((Real.exp (-s * t) * F t : ℝ) : ℂ)) =
        ((∫ t : ℝ in Ioi 0, Real.exp (-s * t) * F t : ℝ) : ℂ) :=
      integral_ofReal (𝕜 := ℂ) (f := fun t : ℝ ↦ Real.exp (-s * t) * F t)
    rw [← heq]
    exact h.2

end LaplaceTransform
