/-
Copyright (c) 2026 Robby Sneiderman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robby Sneiderman
Project repository: https://github.com/optpku/ReasLib
-/
module

public import ReasLib.NumberTheory.LSeries.ZetaZeroCounting
public import ReasLib.NumberTheory.LSeries.ZetaFiniteOrder
public import ReasLib.Analysis.Complex.HadamardFactorization.Summability

/-!
# Counting positive-height zeta zeros

The rectangle fits inside the disk of radius T + 1. The divisor of
the pole-removed function gives the correct multiplicity there. Jensen's
bound applied at twice this radius retains the logarithm in the global
growth estimate. No critical-line hypothesis is needed.
-/

@[expose] public section

open Real Complex Function

namespace riemannZeta

theorem abs_N_le_divisorMass (T : ℝ) :
    |N T| ≤ locallyFinsuppWithin.massClosedBall₀ (MeromorphicOn.divisor riemannZeta₁ Set.univ) (T + 1) := by
  classical
  have hfin := finite_zeroes_rect Set.univ T
  let D := MeromorphicOn.divisor riemannZeta₁ Set.univ
  have hD : 0 ≤ D := Differentiable.divisor_nonneg differentiable_riemannZeta₁
  have he : N T = ∑ ρ ∈ hfin.toFinset, (D ρ : ℝ) := by
    rw [N, zeroes_sum_eq_toFinset_sum _ hfin]
    apply Finset.sum_congr rfl
    intro ρ hρ
    have hn := ne_one_of_zero (hfin.mem_toFinset.mp hρ).2.2
    simp [D, divisor_regularized_eq_order hn]
  rw [he, abs_of_nonneg (Finset.sum_nonneg (fun z _ ↦ by exact_mod_cast hD z)),
    ← locallyFinsuppWithin.sum_supportBall₀]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ ↦ by exact_mod_cast hD z
  intro z hz
  obtain ⟨_, ⟨him, ht⟩, hζ⟩ := hfin.mem_toFinset.mp hz
  have hr := re_mem_Ioo_of_zero_of_im_ne_zero hζ him.ne'
  have hn : ‖z‖ ≤ |T + 1| := by
    refine (norm_le_abs_re_add_abs_im z).trans ?_
    rw [abs_of_pos hr.1, abs_of_pos him, abs_of_pos (by linarith : 0 < T + 1)]
    linarith [hr.2]
  have hd : z ∈ locallyFinsuppWithin.support D := by
    rw [mem_support]
    exact ne_of_gt (show 0 < D z by
      rw [show D z = order z from divisor_regularized_eq_order (ne_one_of_zero hζ)]
      exact one_le_order_of_zero hζ)
  exact locallyFinsuppWithin.mem_supportBall₀.mpr ⟨ne_zero_of_zero hζ, hn, hd⟩

/-- A uniform T log T estimate for positive-height zeros counted with multiplicity. -/
theorem exists_N_le_mul_log :
    ∃ A > 0, ∀ T : ℝ, 2 ≤ T → |N T| ≤ A * T * Real.log T := by
  obtain ⟨C, hC, h⟩ := regularized_log_growth
  let K := |Real.log ‖meromorphicTrailingCoeffAt riemannZeta₁ 0‖|
  have hK : 0 ≤ K := abs_nonneg _
  have h₂ := Real.log_pos one_lt_two
  refine ⟨(12 * C + K) / Real.log 2, by positivity, fun T hT ↦ ?_⟩
  have ht : 0 < T := by linarith
  have hm := locallyFinsuppWithin.massClosedBall₀_divisor_le_of_log_growth
    (g := fun r ↦ C * (1 + r) * Real.log (2 + r)) differentiable_riemannZeta₁ h
    (show 1 ≤ T + 1 by linarith)
  rw [abs_of_pos (by linarith : 0 < 2 * (T + 1))] at hm
  refine (abs_N_le_divisorMass T).trans (hm.trans ?_)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ h₂.le
  have hl : Real.log (2 + 2 * (T + 1)) ≤ 3 * Real.log T := by
    have hpow : 2 + 2 * (T + 1) ≤ T ^ 3 := by
      nlinarith [mul_nonneg ht.le (show 0 ≤ T ^ 2 - 4 by nlinarith)]
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow
  have h₁ : 1 ≤ T * Real.log T := by
    have hlog := Real.one_sub_inv_le_log_of_pos ht
    have hinv : T⁻¹ ≤ (2 : ℝ)⁻¹ := by
      simpa using one_div_le_one_div_of_le zero_lt_two hT
    nlinarith
  have hu : 1 + 2 * (T + 1) ≤ 4 * T := by linarith
  have hmain : C * (1 + 2 * (T + 1)) * Real.log (2 + 2 * (T + 1)) ≤
      C * (4 * T) * (3 * Real.log T) := by
    have := Real.log_nonneg (show 1 ≤ 2 + 2 * (T + 1) by linarith)
    gcongr
  change _ + K ≤ _
  linarith [le_mul_of_one_le_right hK h₁]

end riemannZeta
