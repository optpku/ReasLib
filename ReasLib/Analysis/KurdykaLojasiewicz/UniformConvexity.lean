/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Semicontinuity.Defs
public import ReasLib.Analysis.KurdykaLojasiewicz.Limiting
import Mathlib.Tactic.Linarith
import ReasLib.Topology.MetricSpace.InfDist

/-!
# Kurdyka–Łojasiewicz inequalities from uniform convexity

A proper lower semicontinuous objective with convex epigraph satisfies a
power Kurdyka–Łojasiewicz inequality if its limiting subgradients support
a first-order growth term `c * ‖y - x‖ ^ p`, with `c > 0` and `p ≥ 1`.
At every finite base value the desingularizer is
`s ↦ p * c ^ (-1 / p) * s ^ (1 / p)`. The inequality holds for every
positive finite gap. For strong convexity, `p = 2` gives a square-root
desingularizer.
-/

public section

open scoped RealInnerProductSpace Topology

namespace KurdykaLojasiewicz

/-- An affine lower support bound between finite extended-real
values bounds the real value gap and the growth term by the product of norms. -/
private lemma realGapAddLeMulNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A B : EReal} (hAtop : A ≠ ⊤) (hAbot : A ≠ ⊥) (hBtop : B ≠ ⊤) (hBbot : B ≠ ⊥)
    {v w : E} {k : ℝ} (h : A + ((⟪v, w⟫ + k : ℝ) : EReal) ≤ B) :
    A.toReal - B.toReal + k ≤ ‖v‖ * ‖w‖ := by
  -- Move both finite values to ℝ, then bound the negative of the inner product.
  rw [← EReal.coe_toReal hAtop hAbot, ← EReal.coe_toReal hBtop hBbot, ← EReal.coe_add] at h
  have hReal := EReal.coe_le_coe_iff.mp h
  have hInner := neg_le_of_abs_le (abs_real_inner_le_norm v w)
  linarith only [hReal, hInner]

/-- A positive value gap with power growth forces the slope
to be at least the gap divided by the radius where the growth equals that gap. -/
private lemma uniformGrowthSlopeBound {c p s r a : ℝ} (hc : 0 < c) (hp : 1 ≤ p)
    (hs : 0 < s) (hr : 0 ≤ r) (h : s + c * r ^ p ≤ a * r) :
    s / (s / c) ^ (1 / p) ≤ a := by
  have hpPos := zero_lt_one.trans_le hp
  have hrPos : 0 < r := by
    by_contra! hn
    have hrZero := le_antisymm hn hr
    have hsNonpos : s ≤ 0 := by
      simpa only [hrZero, Real.zero_rpow hpPos.ne', mul_zero, add_zero] using h
    exact hs.not_ge hsNonpos
  let b := (s / c) ^ (1 / p)
  have hb : 0 < b := Real.rpow_pos_of_pos (div_pos hs hc) _
  have hExponent : 1 / p * p = 1 := div_mul_cancel₀ _ hpPos.ne'
  have hBalance : b ^ p = s / c := by
    dsimp only [b]
    rw [← Real.rpow_mul (div_pos hs hc).le, hExponent, Real.rpow_one]
  -- At the balancing radius, the rescaled gap and the rescaled power have unit coefficients.
  have hNormalized : r / b ≤ 1 + (r / b) ^ p := by
    rcases le_total (r / b) 1 with hSmall | hLarge
    · exact hSmall.trans (le_add_of_nonneg_right (Real.rpow_nonneg (div_nonneg hr hb.le) _))
    · have hPower := Real.rpow_le_rpow_of_exponent_le hLarge hp
      rw [Real.rpow_one] at hPower
      exact hPower.trans (le_add_of_nonneg_left zero_le_one)
  have hScale : s * (r / b) ^ p = c * r ^ p := by
    rw [Real.div_rpow hr hb.le, hBalance, div_div_eq_mul_div, ← mul_div_assoc, mul_comm s,
      mul_div_cancel_right₀ _ hs.ne', mul_comm]
  -- Undo the scaling and cancel the positive distance from the slope inequality.
  suffices hSlope : (s / b) * r ≤ a * r from le_of_mul_le_mul_right hSlope hrPos
  calc
    (s / b) * r = s * (r / b) := by rw [div_mul_eq_mul_div, mul_div_assoc]
    _ ≤ s * (1 + (r / b) ^ p) := mul_le_mul_of_nonneg_left hNormalized hs.le
    _ = s + c * r ^ p := by rw [mul_add, mul_one, hScale]
    _ ≤ a * r := h

/-- A proper lower semicontinuous extended-real objective with convex epigraph satisfies the
Kurdyka–Łojasiewicz property on its effective domain if every limiting subgradient gives
the stated first-order power growth bound. The desingularizer is the power function
with coefficient determined by `c` and exponent `1 / p`. The case `p = 2` is strong convexity. -/
theorem atWith_of_uniformConvexity {d : ℕ} (σ : EuclideanSpace ℝ (Fin d) → EReal) {c p : ℝ}
    (hProper : (∀ x, σ x ≠ ⊥) ∧ ∃ x, σ x < ⊤) (hLsc : LowerSemicontinuous σ)
    (hConvex : Convex ℝ {q : EuclideanSpace ℝ (Fin d) × ℝ | σ q.1 ≤ (q.2 : EReal)})
    (hc : 0 < c) (hp : 1 ≤ p)
    (hGrowth : ∀ x y, ∀ v ∈ Subdifferential.limiting σ x,
      σ x + ((⟪v, y - x⟫ + c * Real.rpow ‖y - x‖ p : ℝ) : EReal) ≤ σ y) :
    ∀ x₀, σ x₀ < ⊤ →
      KurdykaLojasiewicz.AtWith σ x₀ (fun s ↦ p * Real.rpow c (-1 / p) * Real.rpow s (1 / p)) := by
  intro x₀ hx₀
  have hPower :
      (fun s ↦ p * Real.rpow c (-1 / p) * Real.rpow s (1 / p)) = klPowerDesingularizer c p := by
    funext s
    rw [klPowerDesingularizer_apply, neg_div]
  have hDesingularizing :
      IsDesingularizingOn ⊤ (fun s ↦ p * Real.rpow c (-1 / p) * Real.rpow s (1 / p)) := by
    rw [hPower]
    exact isDesingularizingOn_top_klPowerDesingularizer hc hp
  -- The slope bound holds at every positive finite gap, so neither window needs shrinking.
  refine ⟨hProper.1 x₀, hx₀, ⊤, Set.univ, EReal.zero_lt_top,
    Filter.univ_mem, hDesingularizing, ?_⟩
  intro y _ hyBot hyTop s hs _
  have hb : 0 < (s / c) ^ (1 / p) := Real.rpow_pos_of_pos (div_pos hs hc) _
  -- The derivative and the norm lower bound are reciprocal at the same gap.
  have hDeriv :
      deriv (fun t ↦ p * Real.rpow c (-1 / p) * Real.rpow t (1 / p)) s =
        (s / c) ^ (1 / p) / s := by
    rw [hPower]
    exact deriv_klPowerDesingularizer hc (zero_lt_one.trans_le hp) hs
  rw [hDeriv]
  refine (Metric.one_le_ofReal_mul_infEDist_iff (div_pos hb hs)).mpr ?_
  intro v hv
  rw [dist_zero_left]
  have hGap := realGapAddLeMulNorm hyTop.ne hyBot hx₀.ne (hProper.1 x₀) (hGrowth y x₀ v hv)
  have hSlope : s / (s / c) ^ (1 / p) ≤ ‖v‖ :=
    uniformGrowthSlopeBound hc hp hs (norm_nonneg _) hGap
  calc
    1 = ((s / c) ^ (1 / p) / s) * (s / (s / c) ^ (1 / p)) := by
      rw [div_mul_div_cancel₀ hs.ne', div_self hb.ne']
    _ ≤ ((s / c) ^ (1 / p) / s) * ‖v‖ :=
      mul_le_mul_of_nonneg_left hSlope (div_nonneg hb.le hs.le)

end KurdykaLojasiewicz
