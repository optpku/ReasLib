/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Integral.Countable
public import Mathlib.NumberTheory.LSeries.Basic
public import ReasLib.Analysis.MellinTransform.Riesz

/-!
# Smoothed sums of Dirichlet coefficients

On any line of absolute convergence, weighting a Dirichlet series by a
vertically integrable Mellin transform recovers the smoothed sum of its
coefficients. The same summable majorant works along the entire line.
-/

public section

open MeasureTheory Complex Real

/-- Mellin inversion on a vertical line for an absolutely convergent
Dirichlet series. Continuity of the weight is only needed on the positive ray. -/
theorem LSeriesSummable.hasSum_mellin {a : ℕ → ℂ} {σ X : ℝ} {f : ℝ → ℂ}
    (ha : LSeriesSummable a σ) (ha₀ : a 0 = 0) (hX : 0 < X)
    (hf : MellinConvergent f σ) (hi : VerticalIntegrable (mellin f) σ)
    (hc : ∀ x > 0, ContinuousAt f x) :
    HasSum (fun n : ℕ ↦ a n * f (n / X))
      ((1 / (2 * π) : ℂ) * ∫ t : ℝ,
        LSeries a (σ + t * I) * mellin f (σ + t * I) * (X : ℂ) ^ (σ + t * I)) := by
  let s (t : ℝ) : ℂ := σ + t * I
  let F (n : ℕ) (t : ℝ) := LSeries.term a (s t) n * mellin f (s t) * (X : ℂ) ^ (s t)
  have hI : Integrable (fun t ↦ mellin f (s t)) := hi
  have hm (n : ℕ) : AEStronglyMeasurable (F n) volume := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [F, LSeries.term_zero, zero_mul]
      exact aestronglyMeasurable_const
    have h₁ : Continuous (fun t ↦ LSeries.term a (s t) n) := by
      simp only [LSeries.term_of_ne_zero hn, s]
      fun_prop (disch := simp [hn])
    have h₂ : Continuous (fun t ↦ (X : ℂ) ^ s t) := by
      unfold s
      fun_prop (disch := simp [hX.ne'])
    exact (h₁.aestronglyMeasurable.mul hI.aestronglyMeasurable).mul h₂.aestronglyMeasurable
  have h := hasSum_integral_of_norm_le_mul hm ha.hasSum.summable.norm
    (hI.norm.mul_const (X ^ σ)) (fun n ↦ Filter.Eventually.of_forall fun t ↦ by
      simp [F, norm_cpow_eq_rpow_re_of_pos hX, LSeries.norm_term_eq, s, mul_assoc])
  have ht (t : ℝ) : ∑' n, F n t =
      LSeries a (s t) * mellin f (s t) * (X : ℂ) ^ s t := by
    simp only [F, tsum_mul_right, LSeries]
  simp_rw [ht] at h
  refine (h.mul_left (1 / (2 * π) : ℂ)).congr_fun fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [ha₀, F]
  have hx := div_pos (Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero hn)) hX
  rw [← mellinInv_mellin_eq σ f hx hf hi (hc _ hx), mellinInv,
    Complex.real_smul, ofReal_div, ofReal_one, ofReal_mul, ofReal_ofNat, mul_left_comm,
    ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  dsimp only [F, s]
  rw [smul_eq_mul, ofReal_div, cpow_neg, div_cpow_ofReal_nonneg (Nat.cast_nonneg n) hX.le,
    ofReal_natCast, inv_div, LSeries.term_of_ne_zero hn]
  ring

open Perron

/-- Perron inversion for Riesz means of arbitrary positive integer order.
The endpoint term vanishes, even for integral X. -/
theorem LSeriesSummable.sum_riesz {a : ℕ → ℂ} {σ X : ℝ} {k : ℕ}
    (ha : LSeriesSummable a σ) (ha₀ : a 0 = 0) (hX : 0 < X) (hs : 0 < σ) (hk : 0 < k) :
    (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, a n * (1 - (n : ℂ) / X) ^ k) =
      (1 / (2 * π) : ℂ) * ∫ t : ℝ,
        LSeries a (σ + t * I) * kernel k (σ + t * I) * (X : ℂ) ^ (σ + t * I) := by
  have h := ha.hasSum_mellin ha₀ hX (mellinConvergent_weight hk (by simpa using hs))
    (verticalIntegrable_mellin_weight hk hs) (fun _ _ ↦ (continuous_weight k).continuousAt)
  have he (t : ℝ) := mellin_weight hk (s := (σ : ℂ) + t * I) (by simpa using hs)
  simp_rw [he] at h
  rw [← h.tsum_eq, tsum_eq_sum (s := Finset.Icc 1 ⌊X⌋₊)]
  · apply Finset.sum_congr rfl
    intro n hn
    have hx := (Nat.le_floor_iff hX.le).mp (Finset.mem_Icc.mp hn).2
    have he := max_eq_left (sub_nonneg.mpr ((div_le_one hX).mpr hx))
    simp only [weight, he, ofReal_sub, ofReal_one, ofReal_div, ofReal_natCast]
  · intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [ha₀]
    have hx : X < n := Nat.floor_lt hX.le |>.mp
      (lt_of_not_ge fun he ↦ hn (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn0, he⟩))
    simp [weight, max_eq_right (sub_nonpos.mpr ((one_le_div hX).mpr hx.le)), zero_pow hk.ne']
