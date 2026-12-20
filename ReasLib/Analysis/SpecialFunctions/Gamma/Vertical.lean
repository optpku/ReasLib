/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import ReasLib.Analysis.InnerProductSpace.LogNorm
public import ReasLib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

/-!
# Gamma on vertical strips

Euler reflection gives the exact size on the critical line. Integrating a
bound for the real part of the digamma function horizontally gives a
uniform Stirling estimate, with an explicit error, throughout a strip.
-/

public section

open Filter Set Topology ComplexConjugate

namespace Complex

/-- The exact norm on the critical line. -/
theorem norm_Gamma_half_add_mul_I_sq (t : ℝ) :
    ‖Gamma (((1 / 2 : ℝ) : ℂ) + t * I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * t) := by
  let z : ℂ := ((1 / 2 : ℝ) : ℂ) + t * I
  have hc : conj z = 1 - z := by
    apply Complex.ext <;> norm_num [z, sub_re, sub_im, add_re, add_im, mul_re, mul_im]
  have hs : sin (Real.pi * z) = (Real.cosh (Real.pi * t) : ℂ) := by
    rw [show (Real.pi : ℂ) * z = (Real.pi : ℂ) / 2 + (↑(Real.pi * t) : ℂ) * I by
      norm_num [z, ofReal_div, ofReal_mul]
      ring]
    simp [sin_add, cos_mul_I]
  apply ofReal_injective
  change ((‖Gamma z‖ ^ 2 : ℝ) : ℂ) = _
  rw [← normSq_eq_norm_sq, ← mul_conj, ← Gamma_conj, hc, Gamma_mul_Gamma_one_sub,
    hs, ofReal_div]

theorem abs_re_digamma_sub_log_abs_im_le {z : ℂ} (hz : 0 ≤ z.re) (ht : 2 ≤ |z.im|) :
    |(digamma z).re - Real.log (abs z.im)| ≤ (3 + z.re) / |z.im| := by
  have hp : 0 < |z.im| := by linarith
  have h := abs_im_le_norm z
  have hd := (abs_re_le_norm _).trans (norm_digamma_sub_log_le hz (ht.trans h))
  rw [sub_re, log_re] at hd
  rw [add_div]
  refine (abs_sub_le _ (Real.log ‖z‖) _).trans (add_le_add
    (hd.trans (div_le_div_of_nonneg_left (by norm_num) hp h)) ?_)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hp h)),
    ← Real.log_div (hp.trans_le h).ne' hp.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos (hp.trans_le h) hp)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne', one_mul]
  simpa only [abs_of_nonneg hz] using norm_le_abs_re_add_abs_im z

/-- Horizontal translation extends the estimate to every fixed strip. -/
theorem abs_re_digamma_sub_log_abs_im_le_of_neg_nat_le {z : ℂ} {n : ℕ}
    (hz : -(n : ℝ) ≤ z.re) (ht : 2 ≤ |z.im|) :
    |(digamma z).re - Real.log (abs z.im)| ≤ (3 + (z.re + n) + n) / |z.im| := by
  have hp : 0 < |z.im| := by linarith
  have hne (m : ℕ) : z ≠ -m := fun h ↦ (abs_pos.mp hp) (by simpa using congrArg im h)
  have hd := abs_re_digamma_sub_log_abs_im_le (z := z + n)
    (by simpa using neg_le_iff_add_nonneg.mp hz) (by simpa using ht)
  simp only [add_im, natCast_im, add_zero, add_re, natCast_re] at hd
  have he : |(digamma z).re - (digamma (z + n)).re| ≤ n / |z.im| := by
    rw [abs_sub_comm, digamma_apply_add_nat hne n, add_re, add_sub_cancel_left]
    refine (abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    refine (Finset.sum_le_sum (g := fun _ ↦ |z.im|⁻¹) (fun k _ ↦ ?_)).trans_eq ?_
    · rw [norm_inv]
      exact inv_anti₀ hp (by simpa using abs_im_le_norm (z + k))
    · simp [div_eq_mul_inv]
  rw [add_div, add_comm]
  exact (abs_sub_le _ (digamma (z + n)).re _).trans (add_le_add he hd)

/-- A quantitative comparison of Gamma norms along a horizontal segment. -/
theorem abs_log_norm_Gamma_sub_le {x y t : ℝ} {n : ℕ}
    (hx : -(n : ℝ) ≤ x) (hy : -(n : ℝ) ≤ y) (ht : 2 ≤ |t|) :
    |Real.log ‖Gamma (y + t * I)‖ - Real.log ‖Gamma (x + t * I)‖ -
      (y - x) * Real.log (abs t)| ≤ (3 + (max x y + n) + n) / |t| * |y - x| := by
  have ht' : 0 < |t| := by linarith
  have hne (u : ℝ) (n : ℕ) : (u : ℂ) + t * I ≠ -n := by
    intro h
    exact (abs_pos.mp ht') (by simpa using congrArg im h)
  refine (convex_Icc (-(n : ℝ)) (max x y)).abs_log_norm_sub_le
    (f := fun u ↦ Gamma (u + t * I)) (v := fun u ↦ deriv Gamma (u + t * I))
    ?_ (fun u _ ↦ Gamma_ne_zero (hne u)) ?_ ⟨hx, le_max_left ..⟩ ⟨hy, le_max_right ..⟩
  · intro u _
    simpa only [Function.comp_def, mul_one] using!
      (((differentiableAt_Gamma _ (hne u)).hasDerivAt.comp (u : ℂ)
        ((hasDerivAt_id' (u : ℂ)).add_const ((t : ℂ) * I))).comp_ofReal)
  · intro u hu
    change |(digamma (u + t * I)).re - Real.log (abs t)| ≤ _
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (add_le_add (add_le_add (le_refl 3) (add_le_add hu.2 le_rfl)) le_rfl) ht'.le)
    simpa using abs_re_digamma_sub_log_abs_im_le_of_neg_nat_le (z := u + t * I)
      (n := n) (by simpa using hu.1)
      (by simpa using ht)


/-- The comparison is uniform when both real parts vary in a bounded
interval and the absolute height tends to infinity in either direction. -/
theorem tendsto_log_norm_Gamma_sub {ι : Type*} {l : Filter ι} {x y t : ι → ℝ} {A : ℝ}
    (ht : Tendsto (fun i ↦ |t i|) l atTop)
    (hb : ∀ᶠ i in l, |x i| ≤ A ∧ |y i| ≤ A) :
    Tendsto (fun i ↦ Real.log ‖Gamma (y i + t i * I)‖ - Real.log ‖Gamma (x i + t i * I)‖ -
      (y i - x i) * Real.log |t i|) l (𝓝 0) := by
  obtain ⟨n, hn⟩ := exists_nat_ge A
  have hn' : 0 ≤ (n : ℝ) := by positivity
  have hlim : Tendsto (fun i ↦ (3 + ((n : ℝ) + n) + n) / |t i| * (n + n : ℝ)) l (𝓝 0) := by
    simpa [div_eq_mul_inv] using (ht.inv_tendsto_atTop.const_mul (3 + ((n : ℝ) + n) + n)).mul_const
      ((n : ℝ) + n)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hb, ht.eventually (eventually_ge_atTop 2)] with i hi hi'
  have hx := abs_le.mp (hi.1.trans hn)
  have hy := abs_le.mp (hi.2.trans hn)
  rw [Real.norm_eq_abs]
  refine (abs_log_norm_Gamma_sub_le hx.1 hy.1 hi').trans ?_
  exact mul_le_mul (div_le_div_of_nonneg_right (by gcongr; exact max_le hx.2 hy.2)
    (abs_nonneg _)) ((abs_sub _ _).trans (add_le_add (hi.2.trans hn) (hi.1.trans hn)))
    (abs_nonneg _) (by positivity)

/-- Exact real form of the reflection identity, including the exponentially
small correction to the leading term. -/
theorem norm_Gamma_half_add_mul_I_eq (t : ℝ) :
    ‖Gamma (((1 / 2 : ℝ) : ℂ) + t * I)‖ =
      Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * |t|) / 2) /
        Real.sqrt (1 + Real.exp (-(2 * (Real.pi * |t|)))) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_Gamma_half_add_mul_I_sq, div_pow, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
  have hc : Real.cosh (Real.pi * t) = Real.cosh (Real.pi * |t|) := by
    rw [← show |Real.pi * t| = Real.pi * |t| by rw [abs_mul, abs_of_pos Real.pi_pos], Real.cosh_abs]
  norm_num
  rw [hc, Real.cosh_eq, show 2 * (-(Real.pi * |t|) / 2) = -(Real.pi * |t|) by ring,
    Real.exp_neg, Real.exp_neg, two_mul (Real.pi * |t|), Real.exp_add]
  field_simp
/-- The critical-line exponential majorant, valid at all heights. -/
theorem norm_Gamma_half_add_mul_I_le (t : ℝ) :
    ‖Gamma (((1 / 2 : ℝ) : ℂ) + t * I)‖ ≤
      Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * |t|) / 2) := by
  rw [norm_Gamma_half_add_mul_I_eq]
  exact div_le_self (by positivity) (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity)))


open Asymptotics

/-- Stirling's equivalent in absolute value. Both tails of every vertical
strip are covered by the same limit. -/
theorem isEquivalent_norm_Gamma_atImInfty {S : Set ℝ} {A : ℝ}
    (hS : ∀ x ∈ S, |x| ≤ A) :
    (fun s ↦ ‖Gamma s‖) ~[atImInfty S]
      (fun s : ℂ ↦ Real.sqrt (2 * Real.pi) * |s.im| ^ (s.re - 1/2) *
        Real.exp (-(Real.pi * |s.im|) / 2)) := by
  have ht : Tendsto (fun s : ℂ ↦ |s.im|) (atImInfty S) atTop :=
    tendsto_abs_im_atImInfty S
  have h₁ := tendsto_log_norm_Gamma_sub (x := fun _ ↦ 1/2) (y := re) (t := im)
    (A := max (1/2) A) ht ((eventually_re_mem S).mono fun s hs ↦
      ⟨by simp, (hS _ hs).trans (le_max_right ..)⟩)
  have h₂ : Tendsto (fun s : ℂ ↦ Real.exp (-(2 * (Real.pi * |s.im|))))
      (atImInfty S) (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((ht.const_mul_atTop Real.pi_pos).const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have h₃ := h₁.rexp.div ((tendsto_const_nhds (x := 1)).add h₂).sqrt (by norm_num)
  rw [Real.exp_zero, add_zero, Real.sqrt_one, div_one] at h₃
  have hp := ht.eventually (eventually_gt_atTop 0)
  apply (isEquivalent_iff_tendsto_one (hp.mono fun s hs ↦ by dsimp; positivity)).mpr
  refine h₃.congr' ?_
  filter_upwards [hp] with s hs
  have hn (x : ℝ) : 0 < ‖Gamma (x + s.im * I)‖ := by
    refine norm_pos_iff.mpr (Gamma_ne_zero fun n h ↦ (abs_pos.mp hs) ?_)
    simpa using congrArg im h
  rw [Pi.div_apply, Pi.div_apply, re_add_im, Real.exp_sub, Real.exp_sub,
    Real.exp_log (by simpa using hn s.re), Real.exp_log (hn (1/2)), mul_comm (s.re - 1/2),
    ← Real.rpow_def_of_pos hs, norm_Gamma_half_add_mul_I_eq]
  field_simp


/-- The factor independent of the real part of the argument in the
vertical asymptotic of the real archimedean gamma factor. -/
private noncomputable def realAmplitude (u : ℝ) :=
  Real.sqrt (2 * Real.pi) * (u / 2) ^ (-(1/2 : ℝ)) * Real.exp (-(Real.pi * (u/2)) / 2)

private theorem realAmplitude_pos {u : ℝ} (hu : 0 < u) : 0 < realAmplitude u := by
  unfold realAmplitude
  positivity

private theorem norm_Gammaℝ_vertical {ι : Type*} {l : Filter ι} {f : ι → ℂ} {A : ℝ}
    (ht : Tendsto (fun i ↦ |(f i).im|) l atTop)
    (hb : ∀ᶠ i in l, |(f i).re| ≤ A) :
    (fun i ↦ ‖Gammaℝ (f i)‖) ~[l] fun i ↦
      (|(f i).im| / (2 * Real.pi)) ^ ((f i).re / 2) * realAmplitude |(f i).im| := by
  have hh : Tendsto (fun i ↦ f i / 2) l (atImInfty {x | |x| ≤ A/2}) := by
    apply tendsto_atImInfty_iff.mpr
    constructor
    · simpa [div_ofNat_im, abs_div] using ht.atTop_div_const (by norm_num : (0 : ℝ) < 2)
    · filter_upwards [hb] with i hi
      simpa [div_ofNat_re, abs_div] using div_le_div_of_nonneg_right hi (by norm_num : (0 : ℝ) ≤ 2)
  have h := (isEquivalent_norm_Gamma_atImInfty (fun _ hx ↦ hx : ∀ x ∈ {x | |x| ≤ A/2}, |x| ≤ A/2)).comp_tendsto hh
  refine ((IsEquivalent.refl (u := fun i ↦ Real.pi ^ (-(f i).re / 2))).mul h).congr_left
    (Eventually.of_forall fun i ↦ ?_) |>.congr_right ?_
  · simp only [Pi.mul_apply, Function.comp_apply, Gammaℝ_def, norm_mul,
      norm_cpow_eq_rpow_re_of_pos Real.pi_pos, div_ofNat_re, neg_re]
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
    simp only [Pi.mul_apply, Function.comp_apply, realAmplitude, div_ofNat_re, div_ofNat_im,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [← div_div, Real.div_rpow (by positivity) Real.pi_pos.le, neg_div,
      Real.rpow_neg Real.pi_pos.le, sub_eq_add_neg, Real.rpow_add (by positivity)]
    ring

/-- The quotient in the functional equation has a pure power main term.
Uniformity includes strips crossing the critical line. -/
theorem isEquivalent_norm_Gammaℝ_ratio {S : Set ℝ} {A : ℝ} (hS : ∀ x ∈ S, |x| ≤ A) :
    (fun s ↦ ‖Gammaℝ (1 - s) / Gammaℝ s‖) ~[atImInfty S]
      (fun s : ℂ ↦ (|s.im| / (2 * Real.pi)) ^ (1 / 2 - s.re)) := by
  have ht := tendsto_abs_im_atImInfty S
  have hb := (eventually_re_mem S).mono fun s hs ↦ hS _ hs
  have h₁ := norm_Gammaℝ_vertical (f := id) ht hb
  have h₂ := norm_Gammaℝ_vertical (f := fun s ↦ 1 - s) (l := atImInfty S) (A := 1 + A)
    (by simpa using ht) (hb.mono fun s hs ↦ by
      simpa only [sub_re, one_re, abs_one] using (abs_sub 1 s.re).trans (add_le_add le_rfl hs))
  refine ((h₂.div h₁).congr_left (Eventually.of_forall fun s ↦ (norm_div _ _).symm)).congr_right ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with s hs
  simp only [Pi.div_apply, id_eq, sub_im, one_im, zero_sub, abs_neg, sub_re, one_re]
  rw [mul_div_mul_right _ _ (realAmplitude_pos hs).ne', ← Real.rpow_sub (by positivity)]
  congr 1
  ring

end Complex
