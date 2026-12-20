/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

import Architect
import ReasLib.Analysis.Complex.CauchyEstimate
import ReasLib.Analysis.Complex.Disc.Automorphism
import ReasLib.Analysis.Complex.Gradient
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Sharp gradient estimates on a disc

Bound the derivative at the centre by taking the limit in the
Borel–Carathéodory inequality. Transport this infinitesimal bound by a disc
automorphism. Applied to the real part of a holomorphic function this gives
a gradient estimate for harmonic functions, in particular for log ‖f‖.
-/

open Metric Set Complex Topology Filter InnerProductSpace

namespace Complex.Disc

variable {M r R : ℝ} {f : ℂ → ℂ} {z c : ℂ}

/-- Borel–Carathéodory with a possibly vanishing real part gap. -/
theorem norm_sub_mul_le_of_re_le (hf : DifferentiableOn ℂ f (ball c R))
    (hb : ∀ w ∈ ball c R, (f w).re ≤ M) (hz : z ∈ ball c R) :
    ‖f z - f c‖ * (R - ‖z - c‖) ≤ 2 * (M - (f c).re) * ‖z - c‖ := by
  have hR := dist_nonneg.trans_lt (mem_ball.mp hz)
  let g : ℂ → ℂ := fun w ↦ f (c + w) - f c
  have hm : MapsTo (fun w ↦ c + w) (ball 0 R) (ball c R) := by
    intro w hw
    simpa [mem_ball, dist_eq_norm] using hw
  have hd : DifferentiableOn ℂ g (ball 0 R) :=
    (hf.comp ((differentiable_const c).add differentiable_id).differentiableOn hm).sub_const _
  have h := sub_nonneg.mpr (hb c (mem_ball_self hR))
  have hlim : Tendsto (fun a : ℝ ↦ 2 * a * ‖z - c‖) (𝓝[>] (M - (f c).re))
      (𝓝 (2 * (M - (f c).re) * ‖z - c‖)) :=
    (continuousAt_const.mul continuousAt_id |>.mul continuousAt_const).continuousWithinAt
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  change M - (f c).re < a at ha
  have hz' : ‖z - c‖ < R := by simpa [mem_ball, dist_eq_norm] using hz
  have hh := borelCaratheodory_zero (h.trans_lt ha) hd
    (fun w hw ↦ (sub_le_sub (hb _ (hm hw)) le_rfl).trans ha.le)
    hR (mem_ball_zero_iff.mpr hz') (by simp [g])
  simpa only [g, add_sub_cancel] using (le_div_iff₀ (sub_pos.mpr hz')).mp hh

/-- Infinitesimal Carathéodory inequality at the centre. -/
theorem norm_deriv_mul_le_of_re_le (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball c R)) (hb : ∀ w ∈ ball c R, (f w).re ≤ M) :
    ‖deriv f c‖ * R ≤ 2 * (M - (f c).re) := by
  have ht : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim := (tendsto_const_nhds (x := 2 * (M - (f c).re))).div
    ((tendsto_const_nhds (x := R)).sub ht) (by simpa using hR.ne')
  rw [sub_zero] at hlim
  rw [← le_div_iff₀ hR]
  refine hf.norm_deriv_le_of_tendsto_sphere_bound (ρ := id) (a := fun _ ↦ f c) hlim ?_
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds hR)] with r hr hrR
  refine ⟨hr, closedBall_subset_ball hrR, fun w hw ↦ ?_⟩
  have h := norm_sub_mul_le_of_re_le hf hb (closedBall_subset_ball hrR (sphere_subset_closedBall hw))
  rw [show ‖w - c‖ = r from (dist_eq_norm w c).symm.trans (mem_sphere.mp hw)] at h
  rw [Pi.div_apply, id_eq, div_mul_eq_mul_div]
  exact (le_div_iff₀ (sub_pos.mpr hrR)).mpr h

/-- Send the origin of the unit disc to any prescribed interior point.
The scale at the origin is the conformal radius of the target disc at z. -/
theorem exists_disc_chart (hz : z ∈ ball c R) :
    ∃ p : ℂ → ℂ, MapsTo p (ball 0 1) (ball c R) ∧ p 0 = z ∧
      DifferentiableOn ℂ p (ball 0 1) ∧
      ‖deriv p 0‖ = (R - ‖z - c‖) * (R + ‖z - c‖) / R := by
  have hR := dist_nonneg.trans_lt (mem_ball.mp hz)
  let a := -((z - c) / (R : ℂ))
  have ha : ‖a‖ < 1 := by
    unfold a
    rw [norm_neg, norm_div, norm_real, Real.norm_of_nonneg hR.le,
      div_lt_one hR]
    simpa [mem_ball, dist_eq_norm] using hz
  let p := fun w ↦ c + (R : ℂ) * diskMoebius a w
  have hd (w : ℂ) (hw : ‖w‖ < 1) : HasDerivAt p
      ((R : ℂ) * ((1 - normSq a) / (1 - star a * w) ^ 2)) w :=
    ((hasDerivAt_diskMoebius (diskMoebius_denominator_ne_zero ha hw.le)).const_mul
      (R : ℂ)).const_add c
  refine ⟨p, ?_, ?_, fun w hw ↦ (hd w (mem_ball_zero_iff.mp hw)).differentiableAt.differentiableWithinAt,
    ?_⟩
  · intro w hw
    unfold p
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
      norm_real, Real.norm_of_nonneg hR.le]
    exact mul_lt_of_lt_one_right hR (norm_diskMoebius_lt_one ha (mem_ball_zero_iff.mp hw))
  · simp [p, diskMoebius, a, mul_div_cancel₀ _ (ofReal_ne_zero.mpr hR.ne')]
  · have h₁ : 0 ≤ 1 - normSq a := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
    rw [(hd _ (by simp)).deriv, mul_zero, sub_zero, one_pow, div_one, norm_mul, norm_real,
      Real.norm_of_nonneg hR.le, ← ofReal_one, ← ofReal_sub, norm_real,
      Real.norm_of_nonneg h₁, normSq_eq_norm_sq]
    dsimp [a]
    rw [norm_neg, norm_div, norm_real, Real.norm_of_nonneg hR.le]
    field_simp
    ring

/-- Sharp Carathéodory estimate at an arbitrary point.
Equality is possible for a half-plane map with pole on the circle. -/
@[blueprint "BorelCaratheodoryDeriv"
  (title := "Sharp derivative form of Borel–Carathéodory")
  (statement := /-- If $\Re f\le M$ on $|w-c|<R$, then
    $|f'(z)|(R-|z-c|)^2\le 2R(M-\Re f(c))$. -/)
  (proof := /-- Pull the centre estimate back along a disc automorphism
    and use the Borel–Carathéodory bound on $\Re(f(c)-f(z))$. -/)]
theorem norm_deriv_mul_sq_le_of_re_le (hf : DifferentiableOn ℂ f (ball c R))
    (hb : ∀ w ∈ ball c R, (f w).re ≤ M) (hz : z ∈ ball c R) :
    ‖deriv f z‖ * (R - ‖z - c‖) ^ 2 ≤ 2 * R * (M - (f c).re) := by
  have hR := dist_nonneg.trans_lt (mem_ball.mp hz)
  have hd : 0 < R - ‖z - c‖ := sub_pos.mpr (by simpa [mem_ball, dist_eq_norm] using hz)
  obtain ⟨p, hm, hp, hdp, hn⟩ := exists_disc_chart hz
  have h := norm_deriv_mul_le_of_re_le one_pos (hf.comp hdp hm) (fun w hw ↦ hb _ (hm hw))
  rw [deriv_comp (0 : ℂ) (hf.differentiableAt (isOpen_ball.mem_nhds (hm (mem_ball_self one_pos))))
    (hdp.differentiableAt (ball_mem_nhds _ one_pos)), norm_mul, hn, mul_one, Function.comp_apply,
    hp, ← mul_div_assoc, div_le_iff₀ hR] at h
  have hsub := norm_sub_mul_le_of_re_le hf hb hz
  have hs : (M - (f z).re) * (R - ‖z - c‖) ≤ (M - (f c).re) * (R + ‖z - c‖) := by
    have he := neg_le_abs (f z - f c).re |>.trans (abs_re_le_norm _)
    rw [sub_re] at he
    linarith only [hsub, mul_le_mul_of_nonneg_right he hd.le]
  apply le_of_mul_le_mul_right _ (show 0 < R + ‖z - c‖ by positivity)
  linarith only [mul_le_mul_of_nonneg_right h hd.le, mul_le_mul_of_nonneg_left hs hR.le]

end Complex.Disc

/-- A one-sided bound on a harmonic function controls the gradient on
any concentric subdisc by the gap at the centre. -/
theorem InnerProductSpace.HarmonicOnNhd.norm_gradient_le_of_le
    {u : ℂ → ℝ} {c z : ℂ} {M r R : ℝ} (hu : HarmonicOnNhd u (ball c R))
    (hb : ∀ w ∈ ball c R, u w ≤ M) (hr : r < R) (hz : z ∈ closedBall c r) :
    ‖gradient u z‖ ≤ 2 * R * (M - u c) / (R - r) ^ 2 := by
  have hz' := closedBall_subset_ball hr hz
  have hc : c ∈ ball c R := mem_ball_self (dist_nonneg.trans_lt (mem_ball.mp hz'))
  obtain ⟨f, hf, he⟩ := hu.exists_analyticOnNhd_ball_re_eq
  have hg := (he.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz')).gradient_eq
  rw [← hg, norm_gradient_re_eq_norm_deriv (hf z hz').differentiableAt, ← he hc,
    le_div_iff₀ (pow_pos (sub_pos.mpr hr) 2)]
  refine le_trans ?_ (Disc.norm_deriv_mul_sq_le_of_re_le hf.differentiableOn
    (fun w hw ↦ (he hw).trans_le (hb w hw)) hz')
  have hd : ‖z - c‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hz
  have := sub_pos.mpr hr
  gcongr

/-- The relative growth of a zero-free holomorphic function controls
its logarithmic derivative, including the constant-modulus case. -/
theorem Complex.Disc.norm_logDeriv_le {c z : ℂ} {f : ℂ → ℂ} {B r R : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball c R)) (hne : ∀ w ∈ ball c R, f w ≠ 0)
    (hb : ∀ w ∈ ball c R, ‖f w‖ ≤ B * ‖f c‖) (hr : r < R) (hz : z ∈ closedBall c r) :
    ‖logDeriv f z‖ ≤ 2 * R * Real.log B / (R - r) ^ 2 := by
  have hz' := closedBall_subset_ball hr hz
  have hc : c ∈ ball c R := mem_ball_self (dist_nonneg.trans_lt (mem_ball.mp hz'))
  have hu : HarmonicOnNhd (fun w ↦ Real.log ‖f w‖) (ball c R) :=
    fun w hw ↦ (hf w hw).harmonicAt_log_norm (hne w hw)
  have hB : B ≠ 0 := left_ne_zero_of_mul
    ((norm_pos_iff.mpr (hne c hc)).trans_le (hb c hc)).ne'
  have him (w : ℂ) (hw : w ∈ ball c R) := Real.log_le_log (norm_pos_iff.mpr (hne w hw)) (hb w hw)
  have he := hu.norm_gradient_le_of_le him hr hz
  rwa [norm_gradient_log_norm (hf z hz').differentiableAt (hne z hz'),
    Real.log_mul hB (norm_ne_zero_iff.mpr (hne c hc)), add_sub_cancel_right] at he
