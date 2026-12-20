/-
Copyright (c) 2026 ReasLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/
module
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# A potential inequality for relaxed ADMM

The multiplier update and the two block support inequalities give a one-step
energy estimate. Support between adjacent second-block iterates bounds the
mixed term by one involving the previous primal residual.

Young's inequality, with different weights for relaxation at most one and
relaxation above one, absorbs the mixed term into a residual correction to
the potential. The resulting decrease bounds weighted squares of the
second-block increment and the new primal residual. Both weights are
positive for relaxation strictly between zero and the golden ratio.
-/

public section
noncomputable section

open InnerProductSpace

namespace ADMM

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A pointwise energy inequality from the two block support pairings.
No completeness, finite dimension, objective functions, or ADMM class is required. -/
private lemma energy_lower_bound_of_block_pairings {rho tau : ℝ} (hne : tau * rho ≠ 0)
    (Y₀ Y₁ Z₀ Z₁ R₁ : F)
    (hupdate : Y₁ - Y₀ = (tau * rho) • R₁)
    (hsupport : 0 ≤
      ⟪-Y₁ - ((1 - tau) * rho) • R₁ + rho • (Z₁ - Z₀), R₁ - Z₁⟫_ℝ +
      ⟪-Y₁ - ((1 - tau) * rho) • R₁, Z₁⟫_ℝ) :
    (‖Y₀‖ ^ 2 - ‖Y₁‖ ^ 2) / (tau * rho) + rho * (‖Z₀‖ ^ 2 - ‖Z₁‖ ^ 2) ≥
      (2 - tau) * rho * ‖R₁‖ ^ 2 + rho * ‖Z₁ - Z₀‖ ^ 2 -
        2 * rho * ⟪Z₁ - Z₀, R₁⟫_ℝ := by
  have hY : Y₀ = Y₁ - (tau * rho) • R₁ := by rw [← hupdate]; abel
  have hD : Z₀ = Z₁ - (Z₁ - Z₀) := by abel
  have hy := norm_sub_sq_real Y₁ ((tau * rho) • R₁)
  rw [← hY, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right] at hy
  have hz := norm_sub_sq_real Z₁ (Z₁ - Z₀)
  rw [← hD] at hz
  have hid :
      ((‖Y₀‖ ^ 2 - ‖Y₁‖ ^ 2) / (tau * rho) + rho * (‖Z₀‖ ^ 2 - ‖Z₁‖ ^ 2)) -
      ((2 - tau) * rho * ‖R₁‖ ^ 2 + rho * ‖Z₁ - Z₀‖ ^ 2 -
        2 * rho * ⟪Z₁ - Z₀, R₁⟫_ℝ) =
      2 * (⟪-Y₁ - ((1 - tau) * rho) • R₁ + rho • (Z₁ - Z₀), R₁ - Z₁⟫_ℝ +
        ⟪-Y₁ - ((1 - tau) * rho) • R₁, Z₁⟫_ℝ) := by
    rw [hy, hz]
    simp only [inner_add_left, inner_sub_left, inner_neg_left, inner_sub_right,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [real_inner_comm Z₁ Z₀]
    have ht : tau ≠ 0 := (mul_ne_zero_iff.mp hne).1
    have hr : rho ≠ 0 := (mul_ne_zero_iff.mp hne).2
    field_simp [ht, hr]
    ring
  linarith [hsupport]

/-- The common cross term after using adjacent second-block support. -/
theorem energy_lower_bound {rho tau : ℝ} (hne : tau * rho ≠ 0)
    (Y₀ Y₁ Z₀ Z₁ R₀ R₁ : F)
    (hupdate : Y₁ - Y₀ = (tau * rho) • R₁)
    (hsupport : 0 ≤
      ⟪-Y₁ - ((1 - tau) * rho) • R₁ + rho • (Z₁ - Z₀), R₁ - Z₁⟫_ℝ +
      ⟪-Y₁ - ((1 - tau) * rho) • R₁, Z₁⟫_ℝ)
    (hadjacent : ⟪rho • R₁ - ((1 - tau) * rho) • R₀, Z₁ - Z₀⟫_ℝ ≤ 0) :
    (‖Y₀‖ ^ 2 - ‖Y₁‖ ^ 2) / (tau * rho) + rho * (‖Z₀‖ ^ 2 - ‖Z₁‖ ^ 2) ≥
      (2 - tau) * rho * ‖R₁‖ ^ 2 + rho * ‖Z₁ - Z₀‖ ^ 2 -
        2 * ((1 - tau) * rho) * ⟪Z₁ - Z₀, R₀⟫_ℝ := by
  have hbase := energy_lower_bound_of_block_pairings hne Y₀ Y₁ Z₀ Z₁ R₁ hupdate hsupport
  simp only [inner_sub_left, real_inner_smul_left] at hadjacent
  rw [real_inner_comm (Z₁ - Z₀) R₁, real_inner_comm (Z₁ - Z₀) R₀] at hadjacent
  linarith

/-- The tau≤1 branch uses ordinary Young. A proof step, not yet a public-interface decision. -/
private lemma energy_small_relaxation {rho tau energy : ℝ} (hrho : 0 < rho)
    (htau : tau ≤ 1) (D R₀ R₁ : F)
    (hbase : (2 - tau) * rho * ‖R₁‖ ^ 2 + rho * ‖D‖ ^ 2 -
      2 * ((1 - tau) * rho) * ⟪D, R₀⟫_ℝ ≤ energy) :
    tau * rho * ‖D‖ ^ 2 + rho * ‖R₁‖ ^ 2 ≤
      energy + ((1 - tau) * rho) * (‖R₀‖ ^ 2 - ‖R₁‖ ^ 2) := by
  have hc := real_inner_le_norm D R₀
  have hsq := sq_nonneg (‖D‖ - ‖R₀‖)
  have hyoung : 2 * ⟪D, R₀⟫_ℝ ≤ ‖D‖ ^ 2 + ‖R₀‖ ^ 2 := by nlinarith
  have hweighted := mul_le_mul_of_nonneg_left hyoung (mul_nonneg (sub_nonneg.mpr htau) hrho.le)
  nlinarith [hbase]

/-- The tau>1 branch uses weighted Young with epsilon=tau. -/
private lemma energy_large_relaxation {rho tau energy : ℝ} (hrho : 0 < rho)
    (htau : 1 < tau) (D R₀ R₁ : F)
    (hbase : (2 - tau) * rho * ‖R₁‖ ^ 2 + rho * ‖D‖ ^ 2 -
      2 * ((1 - tau) * rho) * ⟪D, R₀⟫_ℝ ≤ energy) :
    (1 + tau - tau ^ 2) * rho * ‖D‖ ^ 2 +
      (1 + tau⁻¹ - tau) * rho * ‖R₁‖ ^ 2 ≤
      energy + ((1 - tau⁻¹) * rho) * (‖R₀‖ ^ 2 - ‖R₁‖ ^ 2) := by
  have ht : 0 < tau := lt_trans zero_lt_one htau
  have hc := real_inner_le_norm (-D) R₀
  simp only [inner_neg_left, norm_neg] at hc
  have hyoung := two_mul_le_add_mul_sq (a := ‖D‖) (b := ‖R₀‖) ht
  have hbound : -2 * ⟪D, R₀⟫_ℝ ≤ tau * ‖D‖ ^ 2 + tau⁻¹ * ‖R₀‖ ^ 2 := by linarith
  have hweighted := mul_le_mul_of_nonneg_left hbound (mul_nonneg (sub_nonneg.mpr htau.le) hrho.le)
  have hinv : tau * tau⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  -- Normalize the coefficient before linear combination; no goldenratio bound needed here.
  have hcoef : (tau - 1) * tau⁻¹ = 1 - tau⁻¹ := by nlinarith [hinv]
  have hcoefR : ((tau - 1) * rho) * (tau⁻¹ * ‖R₀‖ ^ 2) =
      ((1 - tau⁻¹) * rho) * ‖R₀‖ ^ 2 := by
    calc
      _ = ((tau - 1) * tau⁻¹) * rho * ‖R₀‖ ^ 2 := by ring
      _ = _ := by rw [hcoef]
  rw [mul_add, hcoefR] at hweighted
  nlinarith [hbase]

/-- One potential inequality for both relaxation regimes. It is a signed lower bound;
strict dissipation/monotonicity requires the later golden-ratio bound. -/
theorem potential_descent {rho tau : ℝ} (hrho : 0 < rho) (htau : 0 < tau)
    (Y₀ Y₁ Z₀ Z₁ R₀ R₁ : F)
    (hupdate : Y₁ - Y₀ = (tau * rho) • R₁)
    (hsupport : 0 ≤
      ⟪-Y₁ - ((1 - tau) * rho) • R₁ + rho • (Z₁ - Z₀), R₁ - Z₁⟫_ℝ +
      ⟪-Y₁ - ((1 - tau) * rho) • R₁, Z₁⟫_ℝ)
    (hadjacent : ⟪rho • R₁ - ((1 - tau) * rho) • R₀, Z₁ - Z₀⟫_ℝ ≤ 0) :
    min tau (1 + tau - tau ^ 2) * rho * ‖Z₁ - Z₀‖ ^ 2 +
      min 1 (1 + tau⁻¹ - tau) * rho * ‖R₁‖ ^ 2 ≤
    (‖Y₀‖ ^ 2 / (tau * rho) + rho * ‖Z₀‖ ^ 2 +
      max (1 - tau) (1 - tau⁻¹) * rho * ‖R₀‖ ^ 2) -
    (‖Y₁‖ ^ 2 / (tau * rho) + rho * ‖Z₁‖ ^ 2 +
      max (1 - tau) (1 - tau⁻¹) * rho * ‖R₁‖ ^ 2) := by
  have hbase := energy_lower_bound (mul_ne_zero htau.ne' hrho.ne')
    Y₀ Y₁ Z₀ Z₁ R₀ R₁ hupdate hsupport hadjacent
  by_cases hs : tau ≤ 1
  · have hi : 1 ≤ tau⁻¹ := (one_le_inv₀ htau).mpr hs
    have hD : tau ≤ 1 + tau - tau ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hs) (add_nonneg htau.le zero_le_one)]
    have hR : (1 : ℝ) ≤ 1 + tau⁻¹ - tau := by linarith
    have hC : 1 - tau⁻¹ ≤ 1 - tau := by linarith
    rw [min_eq_left hD, min_eq_left hR, max_eq_left hC]
    have h := energy_small_relaxation hrho hs (Z₁ - Z₀) R₀ R₁ hbase
    convert h using 1 <;> (try simp only [div_eq_mul_inv]) <;> ring
  · have hl : 1 < tau := lt_of_not_ge hs
    have hi : tau⁻¹ ≤ 1 := (inv_le_one₀ htau).mpr hl.le
    have hD : 1 + tau - tau ^ 2 ≤ tau := by nlinarith [sq_nonneg (tau - 1)]
    have hR : 1 + tau⁻¹ - tau ≤ (1 : ℝ) := by linarith
    have hC : 1 - tau ≤ 1 - tau⁻¹ := by linarith
    rw [min_eq_right hD, min_eq_right hR, max_eq_right hC]
    have h := energy_large_relaxation hrho hl (Z₁ - Z₀) R₀ R₁ hbase
    convert h using 1 <;> (try simp only [div_eq_mul_inv]) <;> ring

end ADMM
