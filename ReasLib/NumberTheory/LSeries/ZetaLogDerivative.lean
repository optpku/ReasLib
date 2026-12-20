/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Analysis.Complex.Disc.LogDerivative
import ReasLib.NumberTheory.LSeries.Nonnegative
import ReasLib.NumberTheory.LSeries.ZetaStripBounds
import ReasLib.NumberTheory.LSeries.ZetaOrder

/-!
# Logarithmic derivatives of zeta on shifted discs

The Euler product bounds zeta from below at the centre and the Abel
integral bounds it from above on the outer circle. A single application
of the disc estimates controls both the local count of zeros with
multiplicity and the error after subtracting their principal parts.
-/

open Complex Metric Set

namespace riemannZeta

local notation "ζ" => riemannZeta

/-- The zeros at distance at most `r` from `3/2 + it`. The centre may have
any height, even if the disc contains the pole. -/
noncomputable def zeroesNear (t r : ℝ) : Finset ℂ :=
  (finite_zeroes_inter (isCompact_closedBall (3 / 2 + I * t) r)).toFinset

@[simp] theorem mem_zeroesNear {t r : ℝ} {a : ℂ} :
    a ∈ zeroesNear t r ↔ ζ a = 0 ∧ ‖a - (3 / 2 + I * t)‖ ≤ r := by
  simp only [zeroesNear, Set.Finite.mem_toFinset, mem_inter_iff, mem_closedBall,
    Complex.dist_eq, zeroes, mem_ofPred_eq, and_comm]

/-- The ratio of the boundary norm to the norm at the centre grows at most
linearly with height, uniformly in the outer radius up to one. -/
theorem exists_disc_growth :
    ∃ M : ℝ, 1 < M ∧ ∀ (t : ℝ), 2 ≤ |t| → ∀ z : ℂ, ‖z - (3/2 + I * t)‖ ≤ 1 →
      ‖ζ z‖ ≤ M * |t| * ‖ζ (3/2 + I * t)‖ := by
  have h₃ : 0 < ‖ζ 3‖ := norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by norm_num))
  have hlt : ‖ζ 3‖ < ‖ζ (3/2)‖ := by
    simpa only [ofReal_div, ofReal_ofNat] using
      norm_riemannZeta_lt_of_lt_re (σ := 3/2) (s := 3) (by norm_num) (by norm_num)
  have h₁ := h₃.trans hlt
  refine ⟨3 * (‖ζ (3/2)‖ / ‖ζ 3‖), one_lt_mul (by norm_num) ((one_lt_div h₃).mpr hlt), ?_⟩
  intro t ht z hz
  have h : ‖ζ z‖ ≤ 3 + |t| := by
    refine (norm_le_on_disc (by norm_num) (by norm_num; exact ht) hz).trans ?_
    norm_num
    linarith
  have hlow : ‖ζ 3‖ / ‖ζ (3/2)‖ ≤ ‖ζ (3/2 + I * t)‖ := by
    rw [← norm_div]
    exact_mod_cast norm_riemannZeta_ratio_le_three_halves t
  refine h.trans ((show 3 + |t| ≤ 3 * |t| by linarith).trans ?_)
  calc
    _ = 3 * (‖ζ (3/2)‖ / ‖ζ 3‖) * |t| * (‖ζ 3‖ / ‖ζ (3/2)‖) := by field_simp
    _ ≤ _ := by gcongr

/-- One constant works for every height, including `|t| = 2`, and on both
sides of the line of absolute convergence. -/
@[blueprint "LogDerivZetaFinalBound"
  (title := "Zero count and logarithmic derivative in a moving disc")
  (statement := /-- For fixed $0\le u<r<1$, on the disc centred at $3/2+it$
    with $|t|\ge 2$, both the number of zeros up to radius $r$ and the error
    in the principal-part expansion up to radius $u$ are $O(\log|t|)$. -/)
  (proof := /-- Apply \ref{ZerosBound} and \ref{FinalBound} to the same
    disc. The Abel integral and Euler product give a growth ratio $O(|t|)$. -/)]
theorem exists_disc_bounds {u r : ℝ} (hu : 0 ≤ u) (hur : u < r) (hr : r < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ |t| →
      ((∑ a ∈ zeroesNear t r, analyticOrderNatAt ζ a : ℕ) : ℝ) ≤ C * Real.log |t| ∧
      ∀ z : ℂ, ‖z - (3/2 + I * t)‖ ≤ u → ζ z ≠ 0 →
        ‖logDeriv ζ z - ∑ a ∈ zeroesNear t r, (analyticOrderNatAt ζ a : ℂ) / (z - a)‖ ≤
          C * Real.log |t| := by
  obtain ⟨M, hM, hg⟩ := exists_disc_growth
  have hM₀ := zero_lt_one.trans hM
  have hlog := Real.log_pos hM
  have h₂ := Real.log_pos one_lt_two
  have hr₀ := hu.trans_lt hur
  let A := 1 + Real.log M / Real.log 2
  let D := max (2 * r / (r - u) ^ 2) (1 / ((1 ^ 2 / r - u) * Real.log (1 / r)))
  have hL : 0 < Real.log (1 / r) := Real.log_pos ((one_lt_div hr₀).mpr hr)
  have hgap : 0 < 1 ^ 2 / r - u := by
    rw [one_pow, sub_pos]
    exact (hur.trans hr).trans ((one_lt_div hr₀).mpr hr)
  have hD : 0 ≤ D := by unfold D; positivity
  have hA : 0 < A := by unfold A; positivity
  refine ⟨max (1 / Real.log (1 / r)) D * A, by positivity, ?_⟩
  intro t ht
  have hT : 1 < |t| := one_lt_two.trans_le ht
  have ha : AnalyticOnNhd ℂ ζ (closedBall (3/2 + I * t) 1) :=
    analyticOnNhd_riemannZeta_closedBall_of_lt_abs_im (by simpa using hT)
  obtain ⟨hc, hd⟩ := Disc.count_and_logDeriv_le hr₀ hr ha
    (riemannZeta_ne_zero_three_halves t) (s := zeroesNear t r) (fun _ ↦ mem_zeroesNear)
    (fun w hw ↦ hg t ht w hw.le)
  have hB : Real.log (M * |t|) ≤ A * Real.log |t| := by
    rw [Real.log_mul hM₀.ne' (zero_lt_one.trans hT).ne', show A = 1 + Real.log M / Real.log 2 from rfl, add_mul, one_mul,
      add_comm (Real.log M)]
    exact add_le_add le_rfl ((div_le_iff₀ h₂).mp (le_rfl : Real.log M / Real.log 2 ≤ _)
      |>.trans (mul_le_mul_of_nonneg_left (Real.log_le_log zero_lt_two ht) (by positivity)))
  have hBt := Real.log_nonneg (one_lt_mul hM.le hT).le
  rw [mul_assoc]
  constructor
  · rw [div_eq_inv_mul, ← one_div] at hc
    exact hc.trans (mul_le_mul (le_max_left _ _) hB hBt (by positivity))
  · intro z hz hn
    exact (hd u hur z hz hn).trans (mul_le_mul (le_max_right _ _) hB hBt (by positivity))

end riemannZeta
