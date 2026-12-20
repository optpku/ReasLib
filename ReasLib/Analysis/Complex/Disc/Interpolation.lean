/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Hadamard

/-!
# Interpolation between concentric discs

Apply the three-lines theorem along each radius. The exponent is uniform
in the centre and in the function, so a single choice works for families
of holomorphic functions on translated discs.
-/

public section

open Set Metric
open Complex.HadamardThreeLines

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Strictly nested radii give a strict interpolation parameter. -/
theorem log_radius_ratio_mem_Ioo {r₀ r R : ℝ} (h₀ : 0 < r₀) (hr : r₀ < r) (hR : r < R) :
    (Real.log r - Real.log r₀) / (Real.log R - Real.log r₀) ∈ Ioo (0 : ℝ) 1 := by
  have hq := sub_pos.mpr (Real.log_lt_log h₀ (hr.trans hR))
  exact ⟨div_pos (sub_pos.mpr (Real.log_lt_log h₀ hr)) hq,
    (div_lt_one hq).mpr (by linarith [Real.log_lt_log (h₀.trans hr) hR])⟩

open Filter Topology in
/-- An arbitrarily small loss in the outer bound suffices to enlarge the
radius across a prescribed intermediate circle. -/
theorem exists_radius_log_ratio_lt {r R ε : ℝ} (hr : 0 < r) (hR : r < R) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < r ∧ r + δ < R ∧
      (Real.log (r + δ) - Real.log (r - δ)) / (Real.log R - Real.log (r - δ)) < ε := by
  let f (δ : ℝ) := (Real.log (r + δ) - Real.log (r - δ)) / (Real.log R - Real.log (r - δ))
  have hp := sub_pos.mpr (Real.log_lt_log hr hR)
  have hc : ContinuousAt f 0 := by
    unfold f
    fun_prop (disch := simp [hr.ne', hp.ne'])
  have h : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < r ∧ r + δ < R ∧ f δ < ε :=
    (gt_mem_nhds hr).and (((continuousAt_const.add continuousAt_id).eventually
      (gt_mem_nhds (by simpa using hR : r + (0 : ℝ) < R))).and
      (hc.eventually (gt_mem_nhds (by simpa [f] using hε : f 0 < ε))))
  have hpos : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  exact (hpos.and (h.filter_mono nhdsWithin_le_nhds)).exists

/-- The three-circles inequality in closed-disc form. -/
theorem norm_le_interp_of_mem_closedBall {r₀ r R : ℝ} (h₀ : 0 < r₀) (hr : r₀ < r) (hR : r < R)
    {f : ℂ → E} {c z : ℂ} {a b : ℝ} (hd : DifferentiableOn ℂ f (ball c R))
    (hc : ContinuousOn f (closedBall c R))
    (ha : ∀ x, ‖x - c‖ ≤ r₀ → ‖f x‖ ≤ a) (hb : ∀ x, ‖x - c‖ ≤ R → ‖f x‖ ≤ b)
    (hz : ‖z - c‖ ≤ r) :
    let p := (Real.log r - Real.log r₀) / (Real.log R - Real.log r₀)
    ‖f z‖ ≤ a ^ (1 - p) * b ^ p := by
  let q := Real.log R - Real.log r₀
  let p := (Real.log r - Real.log r₀) / q
  have hr' := h₀.trans hr
  have hR' := hr'.trans hR
  have hq : 0 < q := sub_pos.mpr (Real.log_lt_log h₀ (hr.trans hR))
  have hp : p ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (log_radius_ratio_mem_Ioo h₀ hr hR)
  let g (w : ℂ) := c + (z - c) / r * exp (Real.log r₀ + w * q)
  have hg : Differentiable ℂ g := by unfold g; fun_prop
  have bound (w : ℂ) : ‖g w - c‖ ≤ Real.exp (Real.log r₀ + w.re * q) := by
    simp only [g, add_sub_cancel_left, norm_mul, norm_div, norm_real, Real.norm_eq_abs,
      abs_of_pos hr', norm_exp, add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact mul_le_of_le_one_left (Real.exp_pos _).le ((div_le_one hr').mpr hz)
  have inner (w : ℂ) (hw : w.re = 0) : ‖g w - c‖ ≤ r₀ := by
    simpa [hw, Real.exp_log h₀] using bound w
  have outer (w : ℂ) (hw : w.re ≤ 1) : ‖g w - c‖ ≤ R := by
    apply (bound w).trans
    rw [← Real.log_le_log_iff (Real.exp_pos _) hR', Real.log_exp]
    have h := mul_le_of_le_one_left hq.le hw
    unfold q at h ⊢
    linarith
  have hcomp : DiffContOnCl ℂ (f ∘ g) (verticalStrip 0 1) := by
    constructor
    · refine hd.comp hg.differentiableOn ?_
      intro w hw
      rw [mem_ball, dist_eq_norm]
      refine (bound w).trans_lt ?_
      rw [← Real.log_lt_log_iff (Real.exp_pos _) hR', Real.log_exp]
      have h := mul_lt_of_lt_one_left hq (show w.re < 1 from hw.2)
      unfold q at h ⊢
      linarith
    · refine hc.comp hg.continuous.continuousOn ?_
      rw [verticalStrip, closure_preimage_re, closure_Ioo zero_ne_one]
      exact fun w hw ↦ mem_closedBall_iff_norm.mpr (outer w hw.2)
  have hB : BddAbove ((norm ∘ (f ∘ g)) '' verticalClosedStrip 0 1) :=
    ⟨b, forall_mem_image.mpr fun w hw ↦ hb _ (outer w hw.2)⟩
  have he := norm_le_interp_of_mem_verticalClosedStrip₀₁' (f ∘ g) (z := p)
    (by simpa [verticalClosedStrip] using hp) hcomp hB
    (fun w hw ↦ ha _ (inner w hw)) (fun w hw ↦ hb _ (outer w (le_of_eq hw)))
  have hg' : g p = z := by
    have hu : Real.log r₀ + p * q = Real.log r := by
      rw [show p * q = _ from div_mul_cancel₀ _ hq.ne', add_sub_cancel]
    unfold g
    rw [← ofReal_mul, ← ofReal_add, hu, ← ofReal_exp, Real.exp_log hr', div_mul_cancel₀ _ (by simp [hr'.ne'])]
    abel
  simpa only [Function.comp_apply, hg', ofReal_re] using he

end Complex
