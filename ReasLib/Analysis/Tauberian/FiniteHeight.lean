/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Fourier.FourierTransform
public import ReasLib.Analysis.Tauberian.ChebyshevBound
public import ReasLib.Analysis.Fourier.TruncatedExponential
import ReasLib.Analysis.Fourier.Dilation
import ReasLib.Analysis.Fourier.Decay
import ReasLib.Analysis.PSeries.Log
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Finite-height estimates for Dirichlet series

The finite-strip version of Wiener–Ikehara gives both a Fourier identity
and the coefficient bounds needed for absolute convergence. Applying the
same positive functional to an exponential cutoff and a Fourier test function
gives the two inequalities of Chirre–Helfgott, Section 2, for any
nonnegative residue. The cutoff counts its endpoint in either orientation.
-/

public section

open Filter Asymptotics Real FourierTransform MeasureTheory Set
open Complex hiding log

/-- A logarithmically weighted absolute sum already gives convergence
to the right of the unit line. -/
theorem LSeriesSummable.of_summable_div_mul_log_rpow {a : ℕ → ℂ} {β : ℝ}
    (ha : Summable (fun n : ℕ ↦ ‖a n‖ / (n * log n ^ β)))
    (σ : ℝ) (hσ : 1 < σ) : LSeriesSummable a σ := by
  have hh := (isLittleO_log_rpow_rpow_atTop β (sub_pos.mpr hσ)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine Summable.of_norm_bounded_eventually_nat ha ?_
  filter_upwards [hh.bound zero_lt_one, eventually_gt_atTop 1] with n h hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hnp := zero_lt_one.trans hn'
  have hl := log_pos hn'
  simp only [Function.comp_apply, Real.norm_of_nonneg (rpow_nonneg hl.le _),
    Real.norm_of_nonneg (rpow_nonneg hnp.le _), one_mul] at h
  rw [LSeries.norm_term_eq, ite_eq_right (by omega), Complex.ofReal_re]
  refine div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
    ((mul_le_mul_of_nonneg_left h hnp.le).trans_eq ?_)
  nth_rw 1 [← Real.rpow_one (n : ℝ)]
  rw [← rpow_add hnp, add_sub_cancel]

namespace LSeries

/-- Power decay of the transform gives summability on the logarithmic mesh. -/
theorem summable_div_mul_fourier_of_decay {a : ℕ → ℂ} {β T x C : ℝ}
    {φ : ℝ → ℂ} (hT : 0 < T) (hx : 0 < x) (hβ : 0 ≤ β)
    (ha : Summable (fun n : ℕ ↦ ‖a n‖ / (n * log n ^ β)))
    (hF : ∀ y : ℝ, y ≠ 0 → ‖𝓕 φ y‖ ≤ C / |y| ^ β) :
    Summable fun n ↦ a n / n * 𝓕 φ (T / (2 * π) * log (n / x)) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hF 1 one_ne_zero)
  refine Summable.of_norm_bounded_eventually_nat (ha.mul_left (C / (T / (4 * π)) ^ β)) ?_
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlog.eventually_ge_atTop (2 * log x), eventually_gt_atTop 1]
    with n hlogn hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hnp := zero_lt_one.trans hn'
  have hl := log_pos hn'
  have hm : T / (4 * π) * log n ≤ T / (2 * π) * log (n / x) := by
    rw [Real.log_div hnp.ne' hx.ne']
    change 2 * log x ≤ log n at hlogn
    field_simp
    linarith
  have hmp : 0 < T / (4 * π) * log n := by positivity
  have hy := hmp.trans_le hm
  rw [norm_mul, Complex.norm_div, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (hF _ hy.ne') (by positivity : 0 ≤ ‖a n‖ / n)).trans ?_
  rw [abs_of_pos hy]
  refine (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hC (rpow_pos_of_pos hmp _) (rpow_le_rpow hmp.le hm hβ))
    (by positivity : 0 ≤ ‖a n‖ / n)).trans_eq ?_
  rw [mul_rpow (by positivity : 0 ≤ T / (4 * π)) hl.le]
  ring

/-- On a finite frequency interval the local pole condition already forces
every logarithmic weight of order greater than one to be summable. -/
theorem summable_div_mul_log_rpow_of_pole {a : ℕ → ℝ} {β A T : ℝ} {G : ℂ → ℂ}
    (ha : 0 ≤ a) (hf : ∀ σ : ℝ, 1 < σ → LSeriesSummable (fun n ↦ (a n : ℂ)) σ)
    (hT : 0 < T) (hG : ContinuousOn G {s | 1 ≤ s.re ∧ s.im ∈ Icc (-T) T})
    (hG' : EqOn G (fun s ↦ LSeries (fun n ↦ (a n : ℂ)) s - A / (s - 1)) {s | 1 < s.re})
    (hβ : 1 < β) : Summable fun n : ℕ ↦ a n / (n * log n ^ β) := by
  obtain ⟨_, h⟩ := exists_sum_range_le_mul_of_pole ha hf hT hG hG'
  exact Real.summable_div_nat_mul_log_rpow_of_sum_range_le ha h hβ

variable {T x A : ℝ} {a : ℕ → ℂ} {G : ℂ → ℂ} {φ : ℝ → ℂ}

private theorem support_dilate (hT : 0 < T)
    (hφ : ∀ t, t ∉ Icc (-1) 1 → φ t = 0) :
    tsupport (fun t ↦ φ (t / T)) ⊆ Icc (-T) T := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  have he : t / T ∈ Icc (-1 : ℝ) 1 := by_contra fun h ↦ ht (hφ _ h)
  simpa [mem_Icc, le_div_iff₀ hT, div_le_iff₀ hT] using he

private theorem integral_tail_dilate (hT : 0 < T)
    (hf : Integrable φ) (hF : Integrable (𝓕 φ)) (h0 : ContinuousAt φ 0) (x : ℝ) :
    ∫ u in Ici (-log x), 𝓕 (fun t ↦ φ (t / T)) (u / (2 * π)) =
      (2 * π : ℂ) * (φ 0 - ∫ y in Iic (-T * log x / (2 * π)), 𝓕 φ y) := by
  have hinv : ∫ y, 𝓕 φ y = φ 0 := by
    trans 𝓕⁻ (𝓕 φ) 0
    · simp [Real.fourierInv_eq]
    · exact hf.fourierInv_fourier_eq hF h0
  have he (u : ℝ) : 𝓕 (fun t ↦ φ (t / T)) (u / (2 * π)) =
      T • 𝓕 φ (T / (2 * π) * u) := by
    rw [Real.fourier_comp_div _ hT.ne',abs_of_pos hT, show T * (u / (2 * π)) = T / (2 * π) * u by ring]
  rw [integral_Ici_eq_integral_Ioi]
  simp_rw [he]
  rw [integral_smul, integral_comp_mul_left_Ioi _ _ (by positivity), smul_smul,
    show T * (T / (2 * π))⁻¹ = 2 * π by field_simp,
    show T / (2 * π) * -log x = -T * log x / (2 * π) by ring, Complex.real_smul]
  push_cast
  congr 1
  rw [eq_sub_iff_add_eq, add_comm, ← hinv]
  simpa only [compl_Iic] using integral_add_compl
    (measurableSet_Iic (a := -T * log x / (2 * π))) hF

private theorem integral_dilate (hT : 0 < T) (hφ : ∀ t, t ∉ Icc (-1) 1 → φ t = 0)
    {z : ℂ} :
    (∫ t : ℝ, G (z + t * I) * φ (t / T) * x ^ (t * I)) =
      ∫ t in Icc (-T) T, φ (t / T) * G (z + t * I) * x ^ (t * I) := by
  rw [integral_indicator measurableSet_Icc |>.symm]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Icc (-T) T
  · simp [ht, mul_comm]
  · have h : t ∉ tsupport (fun t ↦ φ (t / T)) := fun h ↦ ht (support_dilate hT hφ h)
    simp [ht, image_eq_zero_of_notMem_tsupport h]

/-- Damped finite-height identity, before taking the limit to the unit line.
It requires no continuity on the boundary or decay of the Fourier transform. -/
theorem sub_pole_dilate (hT : 0 < T) (hx : 0 < x)
    (hf : ∀ σ : ℝ, 1 < σ → LSeriesSummable a σ)
    (hG' : EqOn G (fun s ↦ LSeries a s - A / (s - 1)) {s | 1 < s.re})
    (hi : Integrable φ) (hφ : ∀ t, t ∉ Icc (-1) 1 → φ t = 0)
    {σ : ℝ} (hσ : 1 < σ) :
    (T : ℂ) * ∑' n, term a σ n * 𝓕 φ (T / (2 * π) * log (n / x)) -
      A * (x ^ (1 - σ) : ℝ) * ∫ u in Ici (-log x),
        rexp (-u * (σ - 1)) * 𝓕 (fun t ↦ φ (t / T)) (u / (2 * π)) =
      ∫ t in Icc (-T) T, φ (t / T) * G (σ + t * I) * x ^ (t * I) := by
  have hk := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (support_dilate hT hφ)
  rw [← integral_dilate hT hφ, ← sub_pole hG' hf (hi.comp_div hT.ne') hk hx σ hσ]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [Real.fourier_comp_div _ hT.ne', abs_of_pos hT, Complex.real_smul,
    ← mul_assoc T, ← div_eq_mul_one_div, mul_left_comm]

/-- Fourier identity at finite height. The remainder of the L-series only
needs to be continuous above the frequency interval. -/
theorem hasSum_mul_fourier_dilate
    (hT : 0 < T) (hx : 0 < x) (hf : ∀ σ : ℝ, 1 < σ → LSeriesSummable a σ)
    (hG : ContinuousOn G {s | 1 ≤ s.re ∧ s.im ∈ Icc (-T) T})
    (hG' : EqOn G (fun s ↦ LSeries a s - A / (s - 1)) {s | 1 < s.re})
    (hi : Integrable φ) (h0 : ContinuousAt φ 0)
    (hφ : ∀ t, t ∉ Icc (-1) 1 → φ t = 0) (hF : Integrable (𝓕 φ))
    (hs : Summable fun n ↦ a n / n * 𝓕 φ (T / (2 * π) * log (n / x))) :
    HasSum (fun n ↦ a n / n * 𝓕 φ (T / (2 * π) * log (n / x)))
      (((∫ t in Icc (-T) T, φ (t / T) * G (1 + t * I) * x ^ (t * I)) +
        A * (2 * π * (φ 0 - ∫ y in Iic (-T * log x / (2 * π)), 𝓕 φ y))) / T) := by
  let ψ (t : ℝ) := φ (t / T)
  have hk : tsupport ψ ⊆ Icc (-T) T := support_dilate hT hφ
  have he (u : ℝ) : 𝓕 ψ u = (T : ℂ) * 𝓕 φ (T * u) := by
    rw [Real.fourier_comp_div _ hT.ne', abs_of_pos hT, Complex.real_smul]
  have hiF : Integrable (𝓕 ψ) := by
    rw [funext he]
    simpa only [div_inv_eq_mul, mul_comm T] using
      ((hF.comp_div (inv_ne_zero hT.ne')).const_mul (T : ℂ))
  have hs' : Summable fun n ↦ a n / n * 𝓕 ψ (1 / (2 * π) * log (n / x)) := by
    refine (hs.mul_left (T : ℂ)).congr fun n ↦ ?_
    rw [he, ← mul_assoc T, ← div_eq_mul_one_div, mul_left_comm]
  have h := hasSum_mul_fourier_of_summable hf
    (hG.mono fun _ ht ↦ ⟨ht.1, hk ht.2⟩) hG' (hi.comp_div hT.ne')
    (isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) hk) hiF hx hs'
  rw [integral_dilate hT hφ, integral_tail_dilate hT hi hF h0] at h
  refine (h.div_const (T : ℂ)).congr_fun fun n ↦ ?_
  rw [he, ← mul_assoc T, ← div_eq_mul_one_div]
  rw [eq_div_iff (Complex.ofReal_ne_zero.mpr hT.ne')]
  ring

open ExponentialKernel

/-- To the left of one use the partial sum up to and including the cutoff.
To the right take the complementary tail, again including the cutoff. -/
@[expose] noncomputable def sumOrTail (a : ℕ → ℝ) (σ x : ℝ) : ℝ :=
  if σ < 1 then ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n / (n ^ σ : ℝ)
  else ∑' n : ℕ, if x ≤ n then a n / (n ^ σ : ℝ) else 0

section Truncation

variable {b : ℕ → ℝ} {σ : ℝ}

private theorem mul_truncated_eq (hT : 0 < T) (hx : 0 < x) (hσ : σ ≠ 1) (n : ℕ) :
    let c := 2 * π * (σ - 1) / T
    x ^ (1 - σ) * (b n / n * truncated |c| (Real.sign c * (T / (2 * π) * log (n / x)))) =
      if σ < 1 then if n ∈ Finset.Icc 1 ⌊x⌋₊ then b n / n ^ σ else 0
      else if x ≤ n then b n / n ^ σ else 0 := by
  intro c
  by_cases hn : n = 0
  · simp [hn, hx.not_ge]
  have hn' : 0 < (n : ℝ) := by positivity
  have hnx := div_pos hn' hx
  rw [truncated_abs_sign, neg_mul, show c * (T / (2 * π) * log (n / x)) =
    (σ - 1) * log (n / x) by unfold c; field_simp]
  have hm : x ^ (1 - σ) * (b n / n * rexp (-((σ - 1) * log (n / x)))) = b n / n ^ σ := by
    rw [show -((σ - 1) * log (n / x)) = log (n / x) * (1 - σ) by ring,
      ← Real.rpow_def_of_pos hnx, div_rpow hn'.le hx.le,
      rpow_sub hn', rpow_one, rpow_sub hx, rpow_one]
    field_simp
  rcases hσ.lt_or_gt with hσ | hσ
  · have hc : 0 ≤ (σ - 1) * log (n / x) ↔ n ∈ Finset.Icc 1 ⌊x⌋₊ := by
      rw [Finset.mem_Icc, Nat.le_floor_iff hx.le,
        and_iff_right (Nat.one_le_iff_ne_zero.mpr hn), ← div_le_one hx,
        ← Real.log_nonpos_iff hnx.le]
      simp [mul_nonneg_iff, (sub_neg.mpr hσ).not_ge, (sub_neg.mpr hσ).le]
    simp only [ite_eq_left hσ, hc]
    split <;> first | exact hm | simp
  · have hc : 0 ≤ (σ - 1) * log (n / x) ↔ x ≤ n := by
      rw [mul_nonneg_iff_of_pos_left (sub_pos.mpr hσ), Real.log_nonneg_iff hnx, le_div_iff₀ hx, one_mul]
    simp only [ite_eq_right hσ.not_gt, hc]
    split <;> first | exact hm | simp

theorem sumOrTail_eq_tsum_truncated (b : ℕ → ℝ) (hT : 0 < T) (hx : 0 < x) (hσ : σ ≠ 1) :
    let c := 2 * π * (σ - 1) / T
    sumOrTail b σ x = x ^ (1 - σ) * ∑' n : ℕ,
      b n / n * truncated |c| (Real.sign c * (T / (2 * π) * log (n / x))) := by
  intro c
  rw [← tsum_mul_left]
  dsimp only [c]
  have he := mul_truncated_eq (b := b) hT hx hσ
  dsimp only at he
  simp_rw [he]
  unfold sumOrTail
  split
  · rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊) (fun n hn ↦ by simp [hn])]
    exact Finset.sum_congr rfl (fun n hn ↦ by simp [hn])
  · rfl

private theorem summable_mul_truncated
    (hb : 0 ≤ b) (hf : ∀ r : ℝ, 1 < r → LSeriesSummable (fun n ↦ (b n : ℂ)) r)
    (hT : 0 < T) (hx : 0 < x) (hσ : σ ≠ 1) :
    let c := 2 * π * (σ - 1) / T
    Summable fun n : ℕ ↦ b n / n * truncated |c| (Real.sign c * (T / (2 * π) * log (n / x))) := by
  intro c
  apply (summable_mul_left_iff (by positivity : x ^ (1 - σ) ≠ 0)).mp
  dsimp only [c]
  have he := mul_truncated_eq (b := b) hT hx hσ
  dsimp only at he
  simp_rw [he]
  by_cases hs : σ < 1
  · apply summable_of_ne_finset_zero (s := Finset.Icc 1 ⌊x⌋₊)
    exact fun n hn ↦ by simp [hn, hs]
  have hs' := lt_of_le_of_ne (le_of_not_gt hs) hσ.symm
  have h := (hf σ hs').norm.indicator {n : ℕ | x ≤ n}
  refine h.congr fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn, hs, Set.indicator, hx.not_ge]
  · simp [hn, hs, Set.indicator, Real.norm_of_nonneg (hb n)]

private theorem weighted_integral_truncated (hT : 0 < T) (hx : 1 ≤ x) (hσ : σ ≠ 1) :
    let c := 2 * π * (σ - 1) / T
    (2 * π * x ^ (1 - σ) / T) * (∫ y in Iic (-T * log x / (2 * π)),
        truncated |c| (Real.sign c * y)) =
      if σ < 1 then 1 / (1 - σ) else 0 := by
  intro c
  have hc : c ≠ 0 := div_ne_zero
    (mul_ne_zero (by positivity) (sub_ne_zero.mpr hσ)) hT.ne'
  have hd : -T * log x / (2 * π) ≤ 0 := by
    have := log_nonneg hx
    rw [neg_mul, neg_div]
    exact neg_nonpos.mpr (by positivity)
  rw [integral_truncated_abs_sign_Iic hc hd]
  have he : c < 0 ↔ σ < 1 := by
    dsimp [c]
    rw [div_lt_iff₀ hT, zero_mul, ← mul_zero (2 * π),
      mul_lt_mul_iff_right₀ (by positivity : 0 < 2 * π), sub_neg]
  simp only [he]
  split
  · have hx' := zero_lt_one.trans_le hx
    have h : rexp (-c * (-T * log x / (2 * π))) = x ^ (σ - 1) := by
      rw [Real.rpow_def_of_pos hx']
      congr 1
      unfold c
      field_simp
    rw [h, show σ - 1 = -(1 - σ) by ring, rpow_neg hx'.le]
    unfold c
    rw [show σ - 1 = -(1 - σ) by ring]
    field_simp [sub_ne_zero.mpr hσ.symm]
  · exact mul_zero _

/-- A single comparison on the logarithmic mesh gives both bounds. A
majorant controls the sum from above and a minorant from below. -/
theorem sumOrTail_bounds {β C : ℝ} (hb : 0 ≤ b)
    (hf : ∀ r : ℝ, 1 < r → LSeriesSummable (fun n ↦ (b n : ℂ)) r)
    (hA : 0 ≤ A) (hT : 0 < T) (hσ : σ ≠ 1) (hx : 1 ≤ x)
    (hG : ContinuousOn G {s | 1 ≤ s.re ∧ s.im ∈ Icc (-T) T})
    (hG' : EqOn G (fun s ↦ LSeries (fun n ↦ (b n : ℂ)) s - A / (s - 1)) {s | 1 < s.re})
    (hi : Integrable φ) (h0 : ContinuousAt φ 0)
    (hφ : ∀ t, t ∉ Icc (-1) 1 → φ t = 0)
    (hβ : 1 < β) (hd : ∀ y : ℝ, y ≠ 0 → ‖𝓕 φ y‖ ≤ C / |y| ^ β) :
    let c := 2 * π * (σ - 1) / T
    let K := fun y ↦ truncated |c| (Real.sign c * y)
    let R := x ^ (1 - σ) / T *
      ((∫ t in Icc (-T) T, φ (t / T) * G (1 + t * I) * x ^ (t * I)).re +
        A * (2 * π * (φ 0).re)) - if σ < 1 then A / (1 - σ) else 0
    ((∀ y, K y ≤ (𝓕 φ y).re) → sumOrTail b σ x ≤ R) ∧
    ((∀ y, (𝓕 φ y).re ≤ K y) → R ≤ sumOrTail b σ x) := by
  intro c K R
  have hx' := zero_lt_one.trans_le hx
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero (by positivity) (sub_ne_zero.mpr hσ)) hT.ne'
  have hF := Real.integrable_fourier_of_div_rpow hβ hi hd
  let v (n : ℕ) := T / (2 * π) * log (n / x)
  let r := -T * log x / (2 * π)
  let F := fun y ↦ (𝓕 φ y).re
  let W := fun w : ℝ → ℝ ↦ x ^ (1 - σ) * (∑' n : ℕ, b n / n * w (v n)) +
    A * ((2 * π * x ^ (1 - σ) / T) * (∫ y in Iic r, w y))
  have hl := summable_div_mul_log_rpow_of_pole hb hf hT hG hG' hβ
  have hs : Summable (fun n : ℕ ↦ ‖(b n : ℂ)‖ / (n * log n ^ β)) := by
    simpa only [Complex.norm_real, Real.norm_of_nonneg (hb _)] using hl
  have he := hasSum_mul_fourier_dilate hT hx' hf hG hG' hi h0 hφ hF
    (summable_div_mul_fourier_of_decay hT hx' (zero_lt_one.trans hβ).le hs hd)
  have hsF : Summable fun n : ℕ ↦ b n / n * F (v n) := by
    convert he.summable.map Complex.reCLM Complex.reCLM.continuous using 1
    ext n
    simp [F, v]
  have hiF : IntegrableOn F (Iic r) := hF.re.integrableOn
  have hsK : Summable fun n : ℕ ↦ b n / n * K (v n) := summable_mul_truncated hb hf hT hx' hσ
  have hiK : IntegrableOn K (Iic r) := (integrable_truncated_abs_sign hc).integrableOn
  have hm {u w : ℝ → ℝ} (hsu : Summable fun n : ℕ ↦ b n / n * u (v n))
      (hsw : Summable fun n : ℕ ↦ b n / n * w (v n))
      (hiu : IntegrableOn u (Iic r)) (hiw : IntegrableOn w (Iic r)) (h : ∀ y, u y ≤ w y) :
      W u ≤ W w := by
    refine add_le_add (mul_le_mul_of_nonneg_left (hsu.tsum_le_tsum ?_ hsw) (by positivity))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (setIntegral_mono hiu hiw h) (by positivity)) hA)
    exact fun n ↦ mul_le_mul_of_nonneg_left (h _) (div_nonneg (hb n) (Nat.cast_nonneg _))
  have hK : W K = sumOrTail b σ x + if σ < 1 then A / (1 - σ) else 0 := by
    unfold W
    rw [sumOrTail_eq_tsum_truncated b hT hx' hσ]
    have he' := weighted_integral_truncated hT hx hσ
    dsimp only [K, v, c, r] at *
    rw [he']
    split <;> ring
  have hE : W F = R + if σ < 1 then A / (1 - σ) else 0 := by
    have ht := congrArg Complex.re he.tsum_eq
    rw [Complex.re_tsum he.summable] at ht
    have hiR : (∫ y in Iic r, 𝓕 φ y).re = ∫ y in Iic r, (𝓕 φ y).re :=
      (integral_re hF.integrableOn).symm
    dsimp only [r] at hiR
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_div, Complex.div_ofReal_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, mul_zero, add_zero, sub_zero, hiR] at ht
    unfold W R F v r
    rw [ht]
    ring
  constructor
  · intro h
    simpa only [hK, hE, add_le_add_iff_right] using hm hsK hsF hiK hiF h
  · intro h
    simpa only [hK, hE, add_le_add_iff_right] using hm hsF hsK hiF hiK h

end Truncation

end LSeries
