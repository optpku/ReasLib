/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.Complex.Disc.Derivative
import ReasLib.Analysis.Complex.Disc.Blaschke

/-!
# The logarithmic derivative on a disc

Subtract the principal parts contributed by the zeros in a closed inner
disc. The remaining terms are the logarithmic derivative of a nonvanishing
function and the reflected poles outside the original disc.
-/

open ComplexConjugate Filter Metric Set Topology

namespace Complex.Disc

variable {f b : ℂ → ℂ} {s : Finset ℂ} {t r R B : ℝ} {z : ℂ}

theorem IsBlaschkeTransform.logDeriv_sub_sum (h : IsBlaschkeTransform f b s r R)
    (hr : 0 < r) (hrR : r < R) (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    (h₀ : f 0 ≠ 0) (hz : z ∈ closedBall (0 : ℂ) r) (hfn : f z ≠ 0) :
    logDeriv f z - ∑ a ∈ s, (analyticOrderNatAt f a : ℂ) / (z - a) =
      logDeriv b z - ∑ a ∈ s, (analyticOrderNatAt f a : ℂ) / (z - R ^ 2 / conj a) := by
  have hzR := closedBall_subset_closedBall hrR.le hz
  have he := (logDeriv_congr_nhds (h.identity z hzR)).eq_of_nhds
  have hn (a : ℂ) (ha : a ∈ s) : z - a ≠ 0 :=
    sub_ne_zero.mpr fun e ↦ hfn ((congrArg f e).trans ((h.zeros a).mp ha).2)
  have hrn (a : ℂ) (ha : a ∈ s) : reflected R a z ≠ 0 :=
    reflected_ne_zero (((h.zeros a).mp ha).1.trans_lt hrR) (by simpa using hzR)
  rw [logDeriv_mul_prod_pow (p := fun a w ↦ w - a)
        (h.analytic z hzR).differentiableAt (h.nonzero z hz)
        (fun _ _ ↦ differentiableAt_id.sub_const _) hn,
      logDeriv_mul_prod_pow (p := reflected R)
        (hf z hzR).differentiableAt hfn
        (fun _ _ ↦ (differentiableAt_const _).sub ((differentiableAt_id.mul_const _).div_const _))
        hrn] at he
  have hsum : ∀ a ∈ s, logDeriv (reflected R a) z = 1 / (z - R ^ 2 / conj a) := by
    intro a ha
    exact logDeriv_reflected (fun e ↦ h₀ ((congrArg f e).symm.trans ((h.zeros a).mp ha).2))
      (hr.trans hrR) z
  simp only [logDeriv_sub, Finset.sum_congr rfl (fun a ha ↦
    congrArg ((analyticOrderNatAt f a : ℂ) * ·) (hsum a ha)), mul_one_div] at he
  linear_combination -he

private theorem weighted_le {X L N D K : ℝ} (hN : 0 ≤ N) (hD : 0 < D)
    (hL : 0 < L) (hX : N * L ≤ X) :
    K * (X - N * L) + N / D ≤ max K (1 / (D * L)) * X := by
  have h : N / D = 1 / (D * L) * (N * L) := by field_simp
  rw [h]
  refine (add_le_add
    (mul_le_mul_of_nonneg_right (le_max_left K (1 / (D * L))) (sub_nonneg.mpr hX))
    (mul_le_mul_of_nonneg_right (le_max_right K _) (mul_nonneg hN hL.le))).trans_eq ?_
  rw [← mul_add, sub_add_cancel]

/-- Uniform error after removing the principal parts of all the zeros
in the intermediate disc. Only a boundary bound relative to `‖f 0‖` is needed. -/
@[blueprint "FinalBound"
  (title := "Logarithmic derivative after subtracting the zeros")
  (statement := /-- Suppose $f(0)\ne 0$ and $|f|\le B|f(0)|$ on $|z|=R$.
    For $|z|\le t<r<R$ away from the zeros, the error in approximating $f'/f$
    by the sum of principal parts for $|a|\le r$ is at most
    $\max(2r/(r-t)^2,1/((R^2/r-t)\log(R/r)))\log B$. -/)
  (proof := /-- Apply \ref{BorelCaratheodoryDeriv} to the logarithm after
    reflection. Each cancelled zero reduces the available log growth by
    $\log(R/r)$ as in \ref{ZerosBound}. Take the larger of the two coefficients. -/)]
theorem IsBlaschkeTransform.norm_logDeriv_sub_sum_le (h : IsBlaschkeTransform f b s r R)
    (ht : t < r) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) (h₀ : f 0 ≠ 0)
    (hb : ∀ w, ‖w‖ = R → ‖f w‖ ≤ B * ‖f 0‖)
    (hz : z ∈ closedBall (0 : ℂ) t) (hfn : f z ≠ 0) :
    ‖logDeriv f z - ∑ a ∈ s, (analyticOrderNatAt f a : ℂ) / (z - a)‖ ≤
      max (2 * r / (r - t) ^ 2) (1 / ((R ^ 2 / r - t) * Real.log (R / r))) * Real.log B := by
  have hz' : ‖z‖ ≤ t := by simpa using hz
  have hr := ((norm_nonneg z).trans hz').trans_lt ht
  have hR := hr.trans hrR
  obtain ⟨hpow, hu⟩ := h.growth hr hrR h₀ hb
  have hl := norm_logDeriv_le
    (h.analytic.mono (ball_subset_closedBall.trans (closedBall_subset_closedBall hrR.le)))
    (fun w hw ↦ h.nonzero w (ball_subset_closedBall hw)) hu ht hz
  have hpn : 0 < (R / r) ^ (∑ a ∈ s, analyticOrderNatAt f a) := by positivity
  have hg := Real.log_le_log hpn hpow
  rw [Real.log_pow] at hg
  rw [Real.log_div (hpn.trans_le hpow).ne' hpn.ne', Real.log_pow, mul_div_right_comm] at hl
  have hp : 0 < R ^ 2 / r - t := by
    rw [sub_pos, lt_div_iff₀ hr, sq]
    exact mul_lt_mul (ht.trans hrR) hrR.le hr hR.le
  rw [h.logDeriv_sub_sum hr hrR hf h₀ (closedBall_subset_closedBall ht.le hz) hfn]
  refine (norm_sub_le _ _).trans ((add_le_add hl ((norm_sum_le _ _).trans ?_)).trans
    (weighted_le (Nat.cast_nonneg _) hp (Real.log_pos ((one_lt_div hr).mpr hrR)) hg))
  · exact (Finset.sum_le_sum (fun a ha ↦ show
        ‖(analyticOrderNatAt f a : ℂ) / (z - R ^ 2 / conj a)‖ ≤
          (analyticOrderNatAt f a : ℝ) / (R ^ 2 / r - t) from by
      rw [norm_div, RCLike.norm_natCast]
      refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp ?_
      have ha' := (h.zeros a).mp ha
      have hne : a ≠ 0 := fun e ↦ h₀ ((congrArg f e).symm.trans ha'.2)
      rw [norm_sub_rev]
      refine le_trans (sub_le_sub ?_ hz') (norm_sub_norm_le _ _)
      rw [norm_div, norm_pow, norm_real, Real.norm_of_nonneg hR.le, norm_conj]
      exact div_le_div_of_nonneg_left (sq_nonneg R) (norm_pos_iff.mpr hne) ha'.1)).trans
      (by rw [← Finset.sum_div, ← Nat.cast_sum])

/-- Simultaneous Jensen and logarithmic derivative estimates about an arbitrary
centre. The same finite set indexes both sums in the original coordinates. -/
theorem count_and_logDeriv_le {c : ℂ} (hr : 0 < r) (hrR : r < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c ≠ 0)
    (hs : ∀ a, a ∈ s ↔ f a = 0 ∧ ‖a - c‖ ≤ r)
    (hb : ∀ w, ‖w - c‖ = R → ‖f w‖ ≤ B * ‖f c‖) :
    ((∑ a ∈ s, analyticOrderNatAt f a : ℕ) : ℝ) ≤ Real.log B / Real.log (R / r) ∧
    ∀ t < r, ∀ z : ℂ, ‖z - c‖ ≤ t → f z ≠ 0 →
      ‖logDeriv f z - ∑ a ∈ s, (analyticOrderNatAt f a : ℂ) / (z - a)‖ ≤
        max (2 * r / (r - t) ^ 2) (1 / ((R ^ 2 / r - t) * Real.log (R / r))) * Real.log B := by
  classical
  let g := fun w ↦ f (w + c)
  have hg : AnalyticOnNhd ℂ g (closedBall 0 R) := by
    intro w hw
    exact (hf (w + c) (by simpa [mem_closedBall, dist_eq] using hw)).comp (f := fun x ↦ x + c)
      (analyticAt_id.add analyticAt_const)
  have hg₀ : g 0 ≠ 0 := by simpa [g] using hc
  have hgB : ∀ w, ‖w‖ = R → ‖g w‖ ≤ B * ‖g 0‖ :=
    fun w hw ↦ by simpa [g] using hb (w + c) (by simpa using hw)
  let S := s.image (· - c)
  have hS : ∀ w, w ∈ S ↔ w ∈ zeroSet r g := by
    intro w
    simp only [S, Finset.mem_image, sub_eq_iff_eq_add, exists_eq_right, hs, add_sub_cancel_right]
    exact and_comm
  have horder (a : ℂ) : analyticOrderNatAt g (a - c) = analyticOrderNatAt f a := by
    have h := analyticOrderAt_comp_of_deriv_ne_zero (f := f) (z₀ := a - c)
      (g := fun z ↦ z + c) (analyticAt_id.add analyticAt_const) (by simp)
    simpa [g, analyticOrderNatAt, Function.comp_def] using congrArg ENat.toNat h
  have hinj : Set.InjOn (· - c) (s : Set ℂ) := fun _ _ _ _ h ↦ sub_left_injective h
  obtain ⟨b, htform⟩ := exists_blaschkeTransform hr hrR hg hg₀ hS
  constructor
  · have h := htform.sum_orders_le hr hrR hg₀ hgB
    rwa [show S = s.image (· - c) from rfl, Finset.sum_image hinj,
      Finset.sum_congr rfl (fun a _ ↦ horder a)] at h
  · intro t ht z hz hne
    have h := htform.norm_logDeriv_sub_sum_le ht hrR hg hg₀ hgB
      (z := z - c) (by simpa using hz) (by simpa [g] using hne)
    have hd : logDeriv g (z - c) = logDeriv f z := by
      simp only [g, logDeriv_apply, deriv_comp_add_const, sub_add_cancel]
    rw [hd, show S = s.image (· - c) from rfl, Finset.sum_image hinj] at h
    simpa only [horder, sub_sub_sub_cancel_right] using h

/-- Moving a principal part a short distance to the left costs at most
its real part at the right endpoint. -/
theorem norm_sub_principal_le_re {w a z : ℂ} (m : ℕ)
    (he : ‖w - z‖ = w.re - z.re) (hg : ‖w - z‖ < z.re - a.re) :
    ‖(m : ℂ) / (z - a) - (m : ℂ) / (w - a)‖ ≤ ((m : ℂ) / (w - a)).re := by
  have hz : z - a ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [h, sub_self] at hg
    exact (norm_nonneg _).not_gt hg
  have hw : w - a ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    rw [h] at he
    linarith [norm_nonneg (w - z), norm_nonneg (a - z)]
  have hh : ‖w - z‖ * ‖w - a‖ ≤ (w.re - a.re) * ‖z - a‖ := by
    calc
      _ ≤ ‖w - z‖ * (‖w - z‖ + ‖z - a‖) := by
        gcongr
        simpa using norm_add_le (w - z) (z - a)
      _ ≤ _ := by
        have h : ‖w - z‖ ≤ ‖z - a‖ := hg.le.trans (sub_re z a ▸ re_le_norm (z - a))
        nlinarith [mul_le_mul_of_nonneg_left h (norm_nonneg (w - z)),
          mul_le_mul_of_nonneg_right hg.le (norm_nonneg (z - a))]
  rw [div_sub_div _ _ hz hw, mul_comm (z - a), ← mul_sub, sub_sub_sub_cancel_right, norm_div, norm_mul,
    norm_mul, norm_natCast, div_re, natCast_re, natCast_im, zero_mul, zero_div, add_zero,
    sub_re, normSq_eq_norm_sq, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (m : ℝ) * ‖w - a‖)]

/-- If two values have the same principal parts up to bounded errors,
a short horizontal displacement preserves the order of the bound.
The estimate is independent of the number of poles and their orders. -/
theorem norm_le_of_principal_parts {z w u v : ℂ} {B : ℝ} (m : ℂ → ℕ)
    (he : ‖w - z‖ = w.re - z.re) (hg : ∀ a ∈ s, ‖w - z‖ < z.re - a.re)
    (hu : ‖u - ∑ a ∈ s, (m a : ℂ) / (z - a)‖ ≤ B)
    (hv : ‖v - ∑ a ∈ s, (m a : ℂ) / (w - a)‖ ≤ B) :
    ‖u‖ ≤ 3 * B + 2 * ‖v‖ := by
  let P (x : ℂ) := ∑ a ∈ s, (m a : ℂ) / (x - a)
  have hd : ‖P z - P w‖ ≤ (P w).re := by
    unfold P
    rw [← Finset.sum_sub_distrib, re_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha ↦
      norm_sub_principal_le_re _ he (hg a ha))
  have hw : ‖P w‖ - ‖v‖ ≤ B := (norm_sub_norm_le _ _).trans ((norm_sub_rev _ _).trans_le hv)
  have hz : ‖u‖ - ‖P z‖ ≤ B := (norm_sub_norm_le _ _).trans hu
  linarith [re_le_norm (P w), norm_sub_norm_le (P z) (P w)]

end Complex.Disc
