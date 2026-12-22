/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Maximum principles on symmetric horizontal strips

For a function bounded near both ends of the strip, the strict version
needs a single point with norm below the boundary bound. The bounds at the
ends and on the boundary may be different.
-/

public section

open Complex Real Filter Set

namespace PhragmenLindelof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {a R M C : ℝ} {f : ℂ → E} {z : ℂ}

theorem horizontal_strip_bounded (ha : 0 < a)
    (hf : AnalyticOnNhd ℂ f {w | |w.im| ≤ a})
    (hM : ∀ w, R ≤ |w.re| → |w.im| ≤ a → ‖f w‖ ≤ M)
    (hb : ∀ w, |w.im| = a → ‖f w‖ ≤ C) (hz : |z.im| ≤ a) : ‖f z‖ ≤ C := by
  refine horizontal_strip (a := -a) (b := a) ?_ ?_ (fun w hw ↦ hb w ?_) (fun w hw ↦ hb w ?_)
    (abs_le.mp hz).1 (abs_le.mp hz).2
  · have hd : AnalyticOnNhd ℂ f (im ⁻¹' Icc (-a) a) :=
      hf.mono fun _ hw ↦ abs_le.mpr hw
    refine ⟨(hd.mono (preimage_mono Ioo_subset_Icc_self)).differentiableOn, ?_⟩
    rw [Complex.closure_preimage_im, closure_Ioo (neg_lt_self ha).ne]
    exact hd.continuousOn
  · refine ⟨0, div_pos Real.pi_pos (sub_pos.mpr (neg_lt_self ha)), 0, .of_bound M ?_⟩
    rw [eventually_inf_principal]
    filter_upwards [tendsto_comap.eventually (eventually_ge_atTop R)] with w hw hw'
    simpa using hM w hw (abs_le.mpr (Ioo_subset_Icc_self hw'))
  · rw [hw, abs_neg, abs_of_pos ha]
  · rw [hw, abs_of_pos ha]

theorem horizontal_strip_strict (ha : 0 < a)
    (hf : AnalyticOnNhd ℂ f {w | |w.im| ≤ a})
    (hM : ∀ w, R ≤ |w.re| → |w.im| ≤ a → ‖f w‖ ≤ M)
    (hb : ∀ w, |w.im| = a → ‖f w‖ < C) (h₀ : ‖f 0‖ < C)
    (hz : |z.im| ≤ a) : ‖f z‖ < C := by
  have h := fun w hw ↦ horizontal_strip_bounded ha hf hM (fun v hv ↦ (hb v hv).le) (z := w) hw
  rcases hz.eq_or_lt with he | hi
  · exact hb _ he
  refine (h _ hz).lt_of_ne fun he ↦ ?_
  let U := im ⁻¹' Ioo (-a) a
  have hc : Convex ℝ U := (convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)
  have hd : DifferentiableOn ℂ f U :=
    hf.differentiableOn.mono fun _ hw ↦ (abs_lt.mpr hw).le
  have hm : IsMaxOn (norm ∘ f) U z := fun w hw ↦
    (h w (abs_lt.mpr hw).le).trans_eq he.symm
  have h0 : (0 : ℂ) ∈ U := abs_lt.mp (by simpa using ha)
  have hconst := norm_eqOn_of_isPreconnected_of_isMaxOn hc.isPreconnected
    (isOpen_Ioo.preimage continuous_im) hd (abs_lt.mp hi) hm
  exact h₀.ne (Eq.trans (hconst h0) he)

end PhragmenLindelof

/-- The positive term in the squared derivative estimate on the lines of height ±π/4. -/
protected lemma Complex.Internal.pi_cosh_two_mul_sub_bounds (x : ℝ) :
    0 < π * Real.cosh (2 * x) - π ^ 2 / 4 - 4 * x ^ 2 := by
  have h_cosh : 1 + 2 * x ^ 2 ≤ Real.cosh (2 * x) := by
    rw [Real.cosh_two_mul, Real.sinh_sq]
    have hx_le := Real.self_le_sinh_iff.mpr (abs_nonneg x)
    linarith [Real.cosh_two_mul x, Real.sinh_sq x,
      show x ^ 2 ≤ Real.sinh x ^ 2 by
        rw [← sq_abs x, ← sq_abs (Real.sinh x), Real.abs_sinh]
        exact pow_le_pow_left₀ (abs_nonneg x) hx_le 2]
  calc 0 < π * (1 - π / 4) := by
        apply mul_pos Real.pi_pos
        linarith [Real.pi_lt_four]
    _ = π - π ^ 2 / 4 := by ring
    _ ≤ (π - π ^ 2 / 4) + (2 * π - 4) * x ^ 2 := by
      have : 0 ≤ 2 * π - 4 := by linarith [Real.pi_gt_three]
      linarith [mul_nonneg this (sq_nonneg x)]
    _ = π * (1 + 2 * x ^ 2) - π ^ 2 / 4 - 4 * x ^ 2 := by ring
    _ ≤ π * Real.cosh (2 * x) - π ^ 2 / 4 - 4 * x ^ 2 := by
      apply sub_le_sub_right
      apply sub_le_sub_right
      exact mul_le_mul_of_nonneg_left h_cosh Real.pi_pos.le

/-- The real inequality for the derivative estimate on the lines of height ±π/2. -/
protected lemma Complex.Internal.half_strip_real_bound (x : ℝ) :
    (x + Real.sinh x * Real.cosh x) ^ 2 + (π / 2) ^ 2 ≤
      (x ^ 2 + (π / 2) ^ 2) * Real.cosh x ^ 4 := by
  have hx : x ^ 2 ≤ Real.sinh x ^ 2 := by
    rw [← sq_abs x, ← sq_abs (Real.sinh x), Real.abs_sinh]
    exact pow_le_pow_left₀ (abs_nonneg x) (Real.self_le_sinh_iff.mpr (abs_nonneg _)) 2
  have ha : 2 ≤ (π / 2) ^ 2 := by nlinarith [Real.pi_gt_three]
  calc
    _ ≤ 2 * Real.sinh x ^ 2 * (1 + Real.cosh x ^ 2) + (π / 2) ^ 2 := by
      nlinarith [sq_nonneg (x - Real.sinh x * Real.cosh x)]
    _ = 2 * (Real.cosh x ^ 4 - 1) + (π / 2) ^ 2 := by
      rw [Real.sinh_sq]
      ring
    _ ≤ (π / 2) ^ 2 * (Real.cosh x ^ 4 - 1) + (π / 2) ^ 2 := by
      gcongr
      exact sub_nonneg.mpr (one_le_pow₀ (Real.one_le_cosh _))
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ Real.cosh x ^ 4 by positivity)]
