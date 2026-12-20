/-
Integration reference: https://github.com/math-inc/strongpnt
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.Meromorphic.LogDeriv
import ReasLib.NumberTheory.LSeries.LogDerivRegion
import ReasLib.Analysis.Complex.RectangularContour
import ReasLib.NumberTheory.PrimeNumberTheoremAnd.SmoothedChebyshev

/-!
# Displacement of the Mellin contour

The rectangle contains a single simple pole. The vertical segment stays
on one line, including at small heights. Reflection and the triangle
inequality are handled by the general rectangular contour estimate.
-/

open Set Function Filter Complex Real MeasureTheory Topology Asymptotics

namespace PrimeNumberTheoremAnd.MellinKernel

local notation "ζ" => riemannZeta

variable (k : MellinKernel)

theorem integrable_smoothedChebyshevIntegrand {ε X b : ℝ}
    (hε : ε ∈ Ioo 0 1) (hX : 0 < X) (hb : b ∈ Ioc 1 2) :
    Integrable (fun t : ℝ ↦ SmoothedChebyshevIntegrand k.ν ε X (b + t * I)) := by
  let f (z : ℂ) := -logDeriv ζ z * (X : ℂ) ^ z
  have h (t : ℝ) : ‖f (b + t * I)‖ ≤ ‖logDeriv ζ b‖ * X ^ b := by
    unfold f
    rw [Complex.norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hX]
    refine mul_le_mul (riemannZeta.norm_logDeriv_le_of_le_re hb.1 (by simp))
      (by simp) (by positivity) (norm_nonneg _)
  have hc : Continuous fun t : ℝ ↦ f (b + t * I) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply ContinuousAt.comp (f := fun t : ℝ ↦ (b : ℂ) + t * I) (g := f) _ (by fun_prop)
    have hre : 1 < ((b : ℂ) + t * I).re := by simpa using hb.1
    have ha := analyticOn_riemannZeta _ (show (b : ℂ) + t * I ≠ 1 from
      fun he ↦ by rw [he, one_re] at hre; exact lt_irrefl _ hre)
    have hn := riemannZeta_ne_zero_of_one_lt_re hre
    exact (ha.deriv.div ha hn).continuousAt.neg.mul
      (continuousAt_const_cpow (ofReal_ne_zero.mpr hX.ne'))
  have hi := k.integrable_mellin hε hb
  convert hi.bdd_mul hc.aestronglyMeasurable (Eventually.of_forall h) using 2
  unfold f SmoothedChebyshevIntegrand
  rw [logDeriv_apply, neg_div]
  ring

/-- Displace the line from `b = 1 + 1/log X` to any `0 < a < 1` on which
the intervening rectangle is free of zeros. -/
theorem smoothedChebyshev_contour
    {ε X a T : ℝ} (hε : ε ∈ Ioo 0 1) (hX : 3 < X) (ha : a ∈ Ioo 0 1) (hT : 0 < T)
    (hh : DifferentiableOn ℂ (logDeriv ζ) ((Icc a 2) ×ℂ (Icc (-T) T) \ {1})) :
    let b := 1 + (Real.log X)⁻¹
    let f := SmoothedChebyshevIntegrand k.ν ε X
    ‖SmoothedChebyshev k.ν ε X - mellin (fun x ↦ (Smooth1 k.ν ε x : ℂ)) 1 * X‖ ≤
      2 * ‖∫ t : ℝ in Ici T, f (b + t * I)‖ +
      2 * ‖HIntegral f a b T‖ + ‖∫ t in -T..T, f (a + t * I)‖ := by
  intro b f
  let z := (a : ℂ) - T * I
  let w := (b : ℂ) + T * I
  let g := fun s : ℂ ↦ mellin (fun x ↦ (Smooth1 k.ν ε x : ℂ)) s * (X : ℂ) ^ s
  have hX₀ : 0 < X := by linarith
  have hL := Real.one_lt_log_of_three_le hX.le
  have hb : b ∈ Ioc 1 2 := by
    have h := inv_lt_one_of_one_lt₀ hL
    have hl := zero_lt_one.trans hL
    exact ⟨lt_add_of_pos_right _ (by positivity), by unfold b; linarith⟩
  have hab : a ≤ b := ha.2.le.trans hb.1.le
  have hTT : -T ≤ T := neg_le_self hT.le
  have rect : Rectangle z w = Icc a b ×ℂ Icc (-T) T := by
    simp [Rectangle, z, w, uIcc_of_le hab, uIcc_of_le hTT]
  have hn : Rectangle z w ∈ 𝓝 (1 : ℂ) := by
    rw [rectangle_mem_nhds_iff, mem_reProdIm]
    simpa [z, w, uIoo, min_eq_left hab, max_eq_right hab, min_eq_left hTT,
      max_eq_right hTT] using And.intro (And.intro ha.2 hb.1) (And.intro (neg_lt_zero.mpr hT) hT)
  have hg : DifferentiableOn ℂ g (Rectangle z w) := by
    intro s h
    rw [rect, mem_reProdIm] at h
    apply DifferentiableAt.differentiableWithinAt
    exact (Smooth1MellinDifferentiable k.smooth k.supp hε k.nonneg k.mass (ha.1.trans_le h.1.1)).mul
      (differentiableAt_fun_id.const_cpow (.inl (ofReal_ne_zero.mpr hX₀.ne')))
  have fe : f = fun s ↦ -logDeriv ζ s * g s := by
    funext s
    simp only [f, g, logDeriv_apply, neg_div, mul_assoc]
  have hf : DifferentiableOn ℂ f (Rectangle z w \ {1}) := by
    rw [fe]
    refine (hh.neg.mono ?_).mul (hg.mono sdiff_subset)
    rw [rect]
    rintro s ⟨⟨hs₁, hs₂⟩, hs₃⟩
    exact ⟨⟨⟨hs₁.1, hs₁.2.trans hb.2⟩, hs₂⟩, hs₃⟩
  have hres : RectangleIntegral' f z w = g 1 := by
    apply ResidueTheoremOnRectangleWithSimplePole' (by simpa [z, w] using hab)
      (by simpa [z, w] using hTT) hn hf
    rw [fe]
    simpa using (riemannZeta.meromorphic 1).isBigO_neg_logDeriv_mul_sub
      riemannZeta.meromorphicOrderAt_one (hg.differentiableAt hn)
  have hi := k.integrable_smoothedChebyshevIntegrand hε hX₀ hb
  have he := norm_verticalIntegral'_sub_rectangleIntegral'_le a T hi
    (smoothedChebyshevIntegrand_conj hX₀)
  change ‖VerticalIntegral' f b - RectangleIntegral' f z w‖ ≤ _ at he
  rw [hres] at he
  simpa only [g, cpow_one] using! he

end PrimeNumberTheoremAnd.MellinKernel
