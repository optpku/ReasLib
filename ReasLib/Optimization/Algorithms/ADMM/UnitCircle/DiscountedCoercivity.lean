/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.Coercivity
public import ReasLib.Optimization.Algorithms.ADMM.UnitCircle.RadialRemainder
import ReasLib.LinearAlgebra.Matrix.PosSemidef.LowerBound
import Mathlib.Tactic.Linarith

/-!
# Coercivity for strict discounts near one

A positive coercivity bound at unit discount and balanced first moments give
a uniform lower bound for the discounted Hermitian supply symbol on the unit
circle when the discount is sufficiently close to one from below. The margin
is a positive constant times the sum of the squared norm of the discounted
delay symbol and the discount deficit. The radial remainder supplies the
bound near zero frequency, and compactness gives uniform control away from it.
-/

public section

open scoped ComplexOrder

namespace ADMM.UnitCircle

/-- For positive `γ` and `κ`, balanced first moments and a unit-discount
coercivity bound imply a uniform lower bound by a positive multiple of
`Complex.normSq (delaySymbol α z) + 1 - α` on the unit circle for strict
discounts sufficiently close to one. The balanced radial remainder supplies
local positivity near zero frequency, and compactness controls the remainder
on the rest of the circle. -/
theorem supplySymbol_discounted_coercivity {ℓ : ℕ} (c : LagWeights ℓ)
    {γ κ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ) (hbalance : BalancedMoments c)
    (hcircle : HasCoercivityBound c γ κ) :
    ∃ c₀ ε : ℝ, 0 < c₀ ∧ 0 < ε ∧ ∀ α : ℝ, 1 - ε < α → α < 1 →
      ∀ z : ℂ, ‖z‖ = 1 →
        (supplySymbol c α γ z -
          ((c₀ * (Complex.normSq (delaySymbol α z) + 1 - α) : ℝ) : ℂ) •
            (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef := by
  obtain ⟨η, hη, hlocal⟩ := supplyRadialRemainder_locally_coercive c hγ hbalance
  obtain ⟨δ, hδ, hlocal⟩ := Metric.eventually_nhds_iff.mp hlocal
  obtain ⟨M, hM, hglobal⟩ := supplyRadialRemainder_uniform_lower_bound c γ
  let c₀ := min κ η / 4
  let ε := min (1 / 2 : ℝ) (min δ (min (δ ^ 2) (κ * δ ^ 2 / (4 * M))))
  have hc₀ : 0 < c₀ := div_pos (lt_min hκ hη) (by norm_num)
  have hcκ : 4 * c₀ ≤ κ := by
    dsimp [c₀]
    linarith [min_le_left κ η]
  have hcη : 4 * c₀ ≤ η := by
    dsimp [c₀]
    linarith [min_le_right κ η]
  have hε : 0 < ε := by
    dsimp [ε]
    exact lt_min (by norm_num) (lt_min hδ
      (lt_min (sq_pos_of_pos hδ) (div_pos (mul_pos hκ (sq_pos_of_pos hδ))
        (mul_pos (by norm_num) hM))))
  have hεhalf : ε ≤ 1 / 2 := min_le_left _ _
  have hεδ : ε ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hεδ2 : ε ≤ δ ^ 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεM : ε ≤ κ * δ ^ 2 / (4 * M) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨c₀, ε, hc₀, hε, ?_⟩
  intro α hαε hα1 z hz
  have hh0 : 0 ≤ 1 - α := sub_nonneg.mpr hα1.le
  have hhε : 1 - α < ε := by linarith
  have hαhalf : 1 / 2 ≤ α := by linarith
  have hh1 : 1 - α ≤ 1 := by linarith
  let D := Complex.normSq (delaySymbol 1 z)
  have hD : 0 ≤ D := Complex.normSq_nonneg _
  have hgeometry : Complex.normSq (delaySymbol α z) + 1 - α ≤ D + 2 * (1 - α) := by
    rw [normSq_delaySymbol hz]
    change (1 - α) ^ 2 + α * D + 1 - α ≤ D + 2 * (1 - α)
    have hαD : α * D ≤ D := by nlinarith [mul_nonneg hh0 hD]
    nlinarith [mul_nonneg hh0 (sub_nonneg.mpr hh1)]
  have htarget : c₀ * (Complex.normSq (delaySymbol α z) + 1 - α) ≤
      c₀ * (D + 2 * (1 - α)) := mul_le_mul_of_nonneg_left hgeometry hc₀.le
  by_cases hnear : dist z 1 < δ
  · have hdist : dist (α, z) ((1 : ℝ), (1 : ℂ)) < δ := by
      rw [Prod.dist_eq]
      apply max_lt_iff.mpr
      refine ⟨?_, hnear⟩
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hα1)]
      linarith [hhε.trans_le hεδ]
    have hR := (hlocal hdist hα1.ne).posSemidef
    have hQ := supplySymbol_radial_lower_bound c hα1.le z (hcircle z hz) hR
    apply hQ.sub_real_smul_one_of_le
    change c₀ * _ ≤ κ * D + (1 - α) * η
    have hcoeff1 : 0 ≤ κ - c₀ := by linarith
    have hcoeff2 : 0 ≤ η - 2 * c₀ := by linarith
    nlinarith [mul_nonneg hcoeff1 hD, mul_nonneg hcoeff2 hh0]
  · have hδD : δ ^ 2 ≤ D := by
      dsimp [D]
      rw [normSq_delaySymbol_one_eq_dist_sq hz]
      exact pow_le_pow_left₀ hδ.le (le_of_not_gt hnear) 2
    have hhD : 1 - α ≤ D := (hhε.trans_le hεδ2).le.trans hδD
    have hhM' : (1 - α) * (4 * M) < κ * δ ^ 2 :=
      (lt_div_iff₀ (mul_pos (by norm_num) hM)).mp (hhε.trans_le hεM)
    have hhM : M * (1 - α) ≤ κ * D / 4 := by
      have hκD := mul_le_mul_of_nonneg_left hδD hκ.le
      nlinarith
    have hR : (supplyRadialRemainder c γ α z -
        ((-M : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef := by
      simpa using hglobal α hαhalf hα1 z hz
    have hQ := supplySymbol_radial_lower_bound c hα1.le z (hcircle z hz) hR
    apply hQ.sub_real_smul_one_of_le
    change c₀ * _ ≤ κ * D + (1 - α) * (-M)
    have hcoeff : 0 ≤ 3 * κ / 4 - 3 * c₀ := by linarith
    nlinarith [mul_nonneg hcoeff hD,
      mul_nonneg hc₀.le (sub_nonneg.mpr hhD)]

end ADMM.UnitCircle
