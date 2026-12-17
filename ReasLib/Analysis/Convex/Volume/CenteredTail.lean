/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# A one-dimensional bound for a centered random variable

A supporting line of the logarithmic upper tail at zero gives an exponential
majorant. Integrating the majorant on the side where it improves on the total
mass yields the sharp factor `exp (-1)`.
-/

public section

noncomputable section

open Set MeasureTheory Real Filter
open scoped ENNReal

namespace Grunbaum

/-- A supporting line at zero, using only geometric interpolation across zero. -/
theorem exists_support {F : ℝ → ℝ} (h0 : 0 < F 0)
    (hl : ∃ x < (0 : ℝ), F 0 < F x) (hr : ∃ y > (0 : ℝ), 0 < F y)
    (hm : ∀ x y a b : ℝ, 0 < a → 0 < b → a + b = 1 → a * x + b * y = 0 →
      F x ^ a * F y ^ b ≤ F 0) :
    ∃ k > (0 : ℝ), ∀ x : ℝ, F x ≤ F 0 * exp (-(k * x)) := by
  let S := {r : ℝ | ∃ x < (0 : ℝ), 0 < F x ∧ r = (log (F x) - log (F 0)) / (-x)}
  obtain ⟨l, hl, hfl⟩ := hl
  have hmemb : (log (F l) - log (F 0)) / (-l) ∈ S := ⟨l, hl, h0.trans hfl, rfl⟩
  have hbound (y : ℝ) (hy : 0 < y) (hfy : 0 < F y) :
      ∀ r ∈ S, r ≤ (log (F 0) - log (F y)) / y := by
    rintro _ ⟨x, hx, hfx, rfl⟩
    have d := sub_pos.mpr (hx.trans hy)
    have ha := div_pos hy d
    have hb := div_pos (neg_pos.mpr hx) d
    have h := hm x y _ _ ha hb (by rw [← add_div, ← sub_eq_add_neg, div_self d.ne'])
      (by field_simp; ring)
    have he := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hfx _) (Real.rpow_pos_of_pos hfy _)) h
    rw [Real.log_mul (Real.rpow_pos_of_pos hfx _).ne' (Real.rpow_pos_of_pos hfy _).ne',
      Real.log_rpow hfx, Real.log_rpow hfy, div_mul_eq_mul_div, div_mul_eq_mul_div,
      ← add_div, div_le_iff₀ d] at he
    rw [div_le_div_iff₀ (neg_pos.mpr hx) hy]
    linarith only [he]
  obtain ⟨z, hz, hfz⟩ := hr
  have hbdd : BddAbove S := ⟨_, hbound z hz hfz⟩
  refine ⟨sSup S, lt_of_lt_of_le (div_pos (sub_pos.mpr (Real.log_lt_log h0 hfl))
    (neg_pos.mpr hl)) (le_csSup hbdd hmemb), ?_⟩
  intro x
  rcases le_or_gt (F x) 0 with h | h
  · exact h.trans (mul_pos h0 (exp_pos _)).le
  rw [← Real.log_le_log_iff h (mul_pos h0 (exp_pos _)), Real.log_mul h0.ne' (exp_pos _).ne',
    Real.log_exp]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hsup : (log (F x) - log (F 0)) / (-x) ≤ sSup S :=
      le_csSup hbdd ⟨x, hx, h, rfl⟩
    linarith only [(div_le_iff₀ (neg_pos.mpr hx)).mp hsup]
  · simp
  · have hsup := csSup_le (show S.Nonempty from ⟨_, hmemb⟩) (hbound x hx h)
    linarith only [(le_div_iff₀ hx).mp hsup]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {X : α → ℝ}

private theorem integral_affine_le (hX : Integrable X μ) (hmean : ∫ x, X x ∂μ = 0)
    {k c : ℝ} (hk : 0 < k)
    (h : ∀ t, μ.real {x | t < X x} ≤ μ.real univ * exp (-(k * t + c))) :
    μ.real univ * c ≤ μ.real univ := by
  let Z := fun x => k * X x + c
  have hi : Integrable Z μ := (hX.const_mul k).add (integrable_const _)
  have hi' : Integrable (fun x => max (Z x) 0) μ := hi.sup (integrable_const 0)
  calc
    μ.real univ * c = ∫ x, Z x ∂μ := by
      unfold Z
      rw [integral_add (hX.const_mul k) (integrable_const _), integral_const_mul, hmean,
        mul_zero, zero_add, integral_const, smul_eq_mul]
    _ ≤ ∫ x, max (Z x) 0 ∂μ := integral_mono hi hi' (fun _ => le_max_left _ _)
    _ = ∫ t in Ioi (0 : ℝ), μ.real {x | t < max (Z x) 0} :=
      hi'.integral_eq_integral_meas_lt (Eventually.of_forall fun _ => le_max_right _ _)
    _ ≤ ∫ t in Ioi (0 : ℝ), μ.real univ * exp (-t) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => measureReal_nonneg)
        ((integrableOn_exp_neg_Ioi 0).const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : (0 : ℝ) < t := ht
      have he : {x | t < max (Z x) 0} = {x | (t - c) / k < X x} := by
        ext x
        simp only [mem_setOf_eq, lt_max_iff, not_lt.mpr ht'.le, or_false,
          div_lt_iff₀ hk, sub_lt_iff_lt_add, Z, mul_comm k]
      have hh := h ((t - c) / k)
      rw [mul_div_cancel₀ _ hk.ne', sub_add_cancel] at hh
      rwa [he]
    _ = μ.real univ := by rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]

/-- A centered variable with a bounded lower end and a log-concave upper tail
puts at least `1/e` of the mass strictly above the mean, provided the tail is
nonzero somewhere above the mean. Only interpolation across zero is required. -/
theorem centered_tail (hX : Integrable X μ) (hmean : ∫ x, X x ∂μ = 0)
    (hl : ∃ t < (0 : ℝ), μ.real {x | t < X x} = μ.real univ)
    (hr : ∃ t > (0 : ℝ), 0 < μ.real {x | t < X x})
    (hm : ∀ x y a b : ℝ, 0 < a → 0 < b → a + b = 1 → a * x + b * y = 0 →
      μ.real {u | x < X u} ^ a * μ.real {u | y < X u} ^ b ≤ μ.real {u | 0 < X u}) :
    μ.real univ * exp (-1) ≤ μ.real {u | 0 < X u} := by
  let F := fun t : ℝ => μ.real {x | t < X x}
  have h0 : 0 < F 0 := by
    obtain ⟨t, ht, h⟩ := hr
    exact lt_of_lt_of_le h (measureReal_mono fun _ hx => ht.trans hx)
  have hV : 0 < μ.real univ := h0.trans_le (measureReal_mono (subset_univ _))
  by_contra! hf
  have hstrict : F 0 < μ.real univ := lt_trans hf
    (mul_lt_of_lt_one_right hV (exp_lt_one_iff.mpr (by norm_num)))
  obtain ⟨l, hl, he⟩ := hl
  obtain ⟨k, hk, h⟩ := exists_support h0 ⟨l, hl, hstrict.trans_eq he.symm⟩ hr hm
  let c := log (μ.real univ) - log (F 0)
  have hc : 1 < c := by
    have he := Real.log_lt_log h0 hf
    rw [Real.log_mul hV.ne' (exp_pos _).ne', Real.log_exp] at he
    unfold c
    linarith only [he]
  have hs : μ.real univ * c ≤ μ.real univ := by
    apply integral_affine_le hX hmean hk
    intro t
    refine (h t).trans_eq ?_
    rw [neg_add, exp_add, show -c = log (F 0) - log (μ.real univ) by
      unfold c; ring, exp_sub, exp_log h0, exp_log hV]
    field_simp
  exact (mul_lt_mul_of_pos_left hc hV).not_ge (by simpa using hs)

end Grunbaum
