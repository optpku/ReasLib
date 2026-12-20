/-
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.NumberTheory.LSeries.ZetaOrder
import ReasLib.NumberTheory.LSeries.Nonnegative
import Mathlib.NumberTheory.LSeries.Nonvanishing

open Complex Filter Topology Set
open scoped ArithmeticFunction

namespace ArithmeticFunction

/-- One summation identity gives convergence, absolute convergence and the
value of the von Mangoldt series, with its zero term included. -/
theorem hasSum_vonMangoldt_div_cpow {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ (Λ n : ℂ) / (n : ℂ) ^ s) (-deriv riemannZeta s / riemannZeta s) := by
  rw [← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs]
  refine (LSeriesSummable_vonMangoldt hs).hasSum.congr_fun fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn]

/-- Absolute convergence on the real axis. -/
theorem summable_vonMangoldt_div_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ ↦ Λ n / (n : ℝ) ^ σ) := by
  rw [← Complex.summable_ofReal]
  exact (hasSum_vonMangoldt_div_cpow (s := σ) hσ).summable.congr fun n ↦ by
    rw [ofReal_div, ofReal_cpow (by positivity), ofReal_natCast]

end ArithmeticFunction

namespace riemannZeta

local notation "ζ" => riemannZeta

open scoped ComplexOrder in
/-- The logarithmic derivative on a closed half-plane of absolute
convergence is bounded by its value at the leftmost real point. -/
theorem norm_logDeriv_le_of_le_re {σ : ℝ} {s : ℂ} (hσ : 1 < σ) (hs : σ ≤ s.re) :
    ‖logDeriv ζ s‖ ≤ ‖logDeriv ζ σ‖ := by
  have h (z : ℂ) (hz : 1 < z.re) :
      ‖logDeriv ζ z‖ = ‖LSeries (fun n ↦ (Λ n : ℂ)) z‖ := by
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz, neg_div,
      norm_neg, logDeriv_apply]
  rw [h s (hσ.trans_le hs), h σ hσ]
  exact LSeries.norm_le_of_nonneg (fun _ ↦ by exact_mod_cast ArithmeticFunction.vonMangoldt_nonneg)
    (ArithmeticFunction.LSeriesSummable_vonMangoldt hσ) hs

/-- Uniform bound on all vertical lines to the right of the pole.
Compactness only enters on the real segment `[1,2]`. -/
theorem exists_logDeriv_le_inv_add :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 < s.re →
      ‖logDeriv ζ s‖ ≤ (s.re - 1)⁻¹ + C := by
  have hK : IsCompact (Complex.ofReal '' Set.Icc (1 : ℝ) 2) := isCompact_Icc.image continuous_ofReal
  obtain ⟨C, hC, hb⟩ := exists_logDeriv_bound_on_compact hK (by
    rintro _ ⟨a, ha, rfl⟩
    exact riemannZeta_ne_zero_of_one_le_re ha.1)
  refine ⟨C + 1, by positivity, fun s hs ↦ ?_⟩
  let a := min s.re 2
  have ha : 1 < a := lt_min hs one_lt_two
  refine (norm_logDeriv_le_of_le_re ha (min_le_left ..)).trans ?_
  have h := hb a ⟨a, ⟨ha.le, min_le_right ..⟩, rfl⟩ (mt ofReal_eq_one.mp ha.ne')
  rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ha.le)] at h
  refine h.trans ?_
  rcases le_total s.re 2 with h₂ | h₂
  · rw [show a = s.re from min_eq_left h₂]
    linarith
  · rw [show a = 2 from min_eq_right h₂]
    norm_num
    linarith [inv_nonneg.mpr (sub_nonneg.mpr hs.le)]

end riemannZeta
