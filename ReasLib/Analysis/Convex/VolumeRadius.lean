/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.Positivity
public import ReasLib.Topology.MetricSpace.Interior

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Set

/-!
# Radius bounds from convex-set volumes

A homothety toward a point of a convex set fits a scaled copy of the set inside
its intersection with a smaller concentric ball. Haar measure scaling then
bounds the inner radius by the outer radius times the dimension-th root of a
volume ratio. With an interior ball and a geometric volume decay hypothesis,
the module also bounds the volume ratio root by an explicit exponential.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, Chapter 3.
-/

public section
noncomputable section
open MeasureTheory
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} [μ.IsAddHaarMeasure]
/-- A positive-volume set containing the center and contained in a closed ball has positive radius. -/
lemma outer_radius_pos_of_positive_measure
    (hdim : 0 < Module.finrank ℝ E)
    {Q : Set E} {xStar : E} {D : ℝ}
    (hxStar : xStar ∈ Q)
    (hQ_pos : 0 < μ.real Q)
    (hQ_subset : Q ⊆ Metric.closedBall xStar D) :
    0 < D := by
  -- The center belongs to the closed ball, so the radius is at least `0`.
  have hD_nonneg : 0 ≤ D := by
    have hxBall : xStar ∈ Metric.closedBall xStar D := hQ_subset hxStar
    simpa [Metric.mem_closedBall] using hxBall
  by_contra hD_pos
  have hD_zero : D = 0 := le_antisymm (le_of_not_gt hD_pos) hD_nonneg
  have hQ_subset_zero : Q ⊆ Metric.closedBall xStar 0 := by
    simpa [hD_zero] using hQ_subset
  have hmono : μ.real Q ≤ μ.real (Metric.closedBall xStar 0) :=
    measureReal_mono hQ_subset_zero measure_closedBall_lt_top.ne
  -- A zero-radius closed ball is a singleton, hence has zero Haar measure in positive dimension.
  have hclosed_zero : μ.real (Metric.closedBall xStar 0) = 0 := by
    rw [Measure.addHaar_real_closedBall μ xStar (show 0 ≤ (0 : ℝ) by simp)]
    simp [zero_pow (Nat.ne_of_gt hdim)]
  rw [hclosed_zero] at hmono
  linarith

/-- If an inner radius exceeds an outer radius, the ball inclusion forces the domain into the comparison set. -/
lemma comparison_set_contains_domain_of_outer_radius_lt
    {Q Sk : Set E} {xStar : E} {D vkStar : ℝ}
    (hQ_subset : Q ⊆ Metric.closedBall xStar D)
    (hball : Metric.closedBall xStar vkStar ∩ Q ⊆ Sk)
    (hDv : D < vkStar) :
    Q ⊆ Sk := by
  intro y hy
  have hyD : y ∈ Metric.closedBall xStar D := hQ_subset hy
  have hyv : y ∈ Metric.closedBall xStar vkStar := by
    rw [Metric.mem_closedBall] at hyD ⊢
    exact le_of_lt (lt_of_le_of_lt hyD hDv)
  exact hball ⟨hyv, hy⟩

/-- A homothety of a convex set toward a contained center lies in the contracted ball and the set. -/
lemma homothety_image_subset_closedBall_inter_of_convex
    {Q : Set E} {xStar : E} {α D : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hQ_convex : Convex ℝ Q) (hxStar : xStar ∈ Q)
    (hQ_subset : Q ⊆ Metric.closedBall xStar D) :
    AffineMap.homothety xStar α '' Q ⊆ Metric.closedBall xStar (α * D) ∩ Q := by
  rintro z ⟨y, hy, rfl⟩
  constructor
  · -- The outer-ball hypothesis contracts to radius `α * D` under homothety.
    rw [Metric.mem_closedBall]
    have hyD : dist y xStar ≤ D := by
      simpa [Metric.mem_closedBall] using hQ_subset hy
    calc
      dist ((AffineMap.homothety xStar α) y) xStar = ‖α‖ * dist xStar y :=
        dist_homothety_center xStar y α
      _ = α * dist y xStar := by
        rw [Real.norm_of_nonneg hα0, dist_comm]
      _ ≤ α * D := mul_le_mul_of_nonneg_left hyD hα0
  · -- Convexity keeps the entire segment from `xStar` to `y` inside `Q`.
    rw [AffineMap.homothety_eq_lineMap]
    exact hQ_convex.lineMap_mem hxStar hy ⟨hα0, hα1⟩

/-- Real-valued additive Haar measure scales by `α ^ Module.finrank ℝ E` under a nonnegative homothety. -/
lemma measureReal_homothety_image
    {Q : Set E} {xStar : E} {α : ℝ}
    (hα0 : 0 ≤ α) :
    μ.real (AffineMap.homothety xStar α '' Q) = α ^ Module.finrank ℝ E * μ.real Q := by
  -- Rewrite the owner-level ENNReal scaling law through `μ.real`.
  rw [MeasureTheory.Measure.real, Measure.addHaar_image_homothety]
  rw [ENNReal.toReal_ofReal_mul]
  · simp [MeasureTheory.Measure.real, abs_of_nonneg, hα0]
  · positivity

/-- A lower bound on a scaled volume yields the corresponding real-power bound on the scale factor. -/
lemma alpha_le_volume_ratio_rpow_of_measure_bound
    (hdim : 0 < Module.finrank ℝ E)
    {Q Sk : Set E} {α : ℝ}
    (hQ_pos : 0 < μ.real Q)
    (hα0 : 0 ≤ α)
    (hmeasure : α ^ Module.finrank ℝ E * μ.real Q ≤ μ.real Sk) :
    α ≤ Real.rpow (μ.real Sk / μ.real Q) (1 / (Module.finrank ℝ E : ℝ)) := by
  have hratio_nonneg : 0 ≤ μ.real Sk / μ.real Q := by
    positivity
  have hpow_le : α ^ Module.finrank ℝ E ≤ μ.real Sk / μ.real Q := by
    exact (le_div_iff₀ hQ_pos).2 hmeasure
  have hdim_pos_real : 0 < (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast hdim
  -- Take the `Module.finrank ℝ E`-th root after dividing by the positive denominator.
  have hroot :=
    (Real.le_rpow_inv_iff_of_pos hα0 hratio_nonneg hdim_pos_real).2 (by
      simpa [Real.rpow_natCast] using hpow_le)
  simpa [one_div] using hroot

/-- For a convex set `Q` of positive Haar volume in a finite-dimensional real normed space,
with center `xStar ∈ Q`, outer radius `0 < D`, and `Q ⊆ B(xStar, D)`, any measurable
`Sk ⊆ Q` containing `B(xStar, vkStar) ∩ Q` satisfies
`vkStar ≤ D * (μ.real Sk / μ.real Q) ^ (1 / Module.finrank ℝ E)` whenever
`vkStar ≤ D` and `0 < Module.finrank ℝ E`. -/
-- Proof sketch: the standing radius comparison gives `vkStar ≤ D`, so one can normalize
-- `α = vkStar / D ∈ [0, 1]`.
-- Since `xStar ∈ Q` and `Q` is convex, the homothetic copy `(1 - α) • xStar + α • Q` lies in
-- `Q`; because `Q ⊆ Metric.closedBall xStar D`, that same set also lies in
-- `Metric.closedBall xStar vkStar`. Hence it is contained in `Sk`. Taking volumes and using
-- translation invariance together with the scaling rule yields
-- `μ.real Sk ≥ α ^ Module.finrank ℝ E * μ.real Q`, which rearranges to the claimed bound.
theorem inner_ball_radius_le_outer_radius_mul_volume_ratio_rpow_of_convex
    (hdim : 0 < Module.finrank ℝ E)
    {Q Sk : Set E} {xStar : E} {D vkStar : ℝ}
    (hQ_convex : Convex ℝ Q) (hxStar : xStar ∈ Q)
    (hQ_pos : 0 < μ.real Q)
    (hD_pos : 0 < D)
    (hvkStar_le : vkStar ≤ D)
    (hQ_subset : Q ⊆ Metric.closedBall xStar D)
    (hSk_meas : MeasurableSet Sk)
    (hSk_subset : Sk ⊆ Q)
    (hball : Metric.closedBall xStar vkStar ∩ Q ⊆ Sk) :
    vkStar ≤
      D *
        Real.rpow
          (μ.real Sk / μ.real Q)
          (1 / (Module.finrank ℝ E : ℝ)) := by
  let α : ℝ := vkStar / D
  have hD_nonneg : 0 ≤ D := le_of_lt hD_pos
  have hD_ne : D ≠ 0 := ne_of_gt hD_pos
  have hSk_subset_ball : Sk ⊆ Metric.closedBall xStar D := by
    -- The comparison set inherits the outer-ball bound from `Q`.
    intro y hy
    exact hQ_subset (hSk_subset hy)
  have hSk_finite : μ Sk ≠ ⊤ := by
    -- This finiteness side condition is needed to compare `μ.real` by monotonicity.
    exact measure_ne_top_of_subset hSk_subset_ball measure_closedBall_lt_top.ne
  by_cases hvk_nonneg : 0 ≤ vkStar
  · have hα0 : 0 ≤ α := by
      -- The normalized radius is nonnegative in the main geometric branch.
      dsimp [α]
      exact div_nonneg hvk_nonneg hD_nonneg
    have hα1 : α ≤ 1 := by
      -- The standing outer-radius bound forces `α ∈ [0, 1]`.
      dsimp [α]
      exact (div_le_iff₀ hD_pos).2 (by simpa using hvkStar_le)
    have hα_mul : α * D = vkStar := by
      -- Clearing the denominator recovers the original radius.
      dsimp [α]
      field_simp [hD_ne]
    have hhom_subset :
        AffineMap.homothety xStar α '' Q ⊆ Metric.closedBall xStar vkStar ∩ Q := by
      -- The convex homothety image lands in the inner ball after rewriting `α * D = vkStar`.
      intro z hz
      have hz' :=
        homothety_image_subset_closedBall_inter_of_convex
          hα0 hα1 hQ_convex hxStar hQ_subset hz
      simpa [hα_mul] using hz'
    have hmeasure :
        α ^ Module.finrank ℝ E * μ.real Q ≤ μ.real Sk := by
      -- Volume monotonicity plus the homothety scaling rule yields the key comparison.
      have hmono :
          μ.real (AffineMap.homothety xStar α '' Q) ≤ μ.real Sk :=
        measureReal_mono (Set.Subset.trans hhom_subset hball) hSk_finite
      simpa [measureReal_homothety_image (μ := μ) (Q := Q) (xStar := xStar) hα0] using hmono
    have hα_le :
        α ≤ Real.rpow (μ.real Sk / μ.real Q) (1 / (Module.finrank ℝ E : ℝ)) :=
      alpha_le_volume_ratio_rpow_of_measure_bound (μ := μ) hdim hQ_pos hα0 hmeasure
    -- Multiply the normalized estimate by `D` to recover the claimed radius bound.
    calc
      vkStar = D * α := by rw [mul_comm, hα_mul]
      _ ≤
          D *
            Real.rpow
              (μ.real Sk / μ.real Q)
              (1 / (Module.finrank ℝ E : ℝ)) :=
        mul_le_mul_of_nonneg_left hα_le hD_nonneg
  · have hratio_nonneg : 0 ≤ μ.real Sk / μ.real Q := by
      positivity
    have hrhs_nonneg :
        0 ≤
          D *
            Real.rpow
              (μ.real Sk / μ.real Q)
              (1 / (Module.finrank ℝ E : ℝ)) := by
      -- The right-hand side is nonnegative, so any negative `vkStar` is already bounded by it.
      exact mul_nonneg hD_nonneg (Real.rpow_nonneg hratio_nonneg _)
    have hvk_neg : vkStar < 0 := lt_of_not_ge hvk_nonneg
    exact le_trans (le_of_lt hvk_neg) hrhs_nonneg

end

section

open MeasureTheory

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

-- Convert the extended measure bound to real volumes before taking the dimension root.
-- In the positive-denominator case, use the contained open ball to bound the volume of Q
-- from below. Haar scaling gives the radius ratio, and the scalar exponential majorant
-- bounds the remaining geometric factor.
/-- Let `d > 0` be the dimension of a finite-dimensional real normed space and let
`δ = 1 - 1 / (d + 1)^2`. Suppose `Q` contains an open ball of radius `ρ > 0`, `R ≥ 0`,
and the additive Haar measure of `Ek` is at most `δ^(k * d / 2)` times that of
the closed ball of radius `R` about `x0`. The `d`-th root of the real volume ratio
of `Ek` to `Q` is bounded by `δ^(k / 2)` times the corresponding closed-ball ratio root.
That geometric bound is at most `(R / ρ) * exp (-k / (2 * (d + 1)^2))`. -/
theorem volume_ratio_rpow_decay_under_interior_ball_condition
    (hdim : 0 < Module.finrank ℝ E) {μ : Measure E} [μ.IsAddHaarMeasure]
    {Q : Set E} {ρ : ℝ} (hQ : Q.SatisfiesInteriorBallCondition ρ)
    {x0 : E} {R : ℝ} (hR : 0 ≤ R) (k : ℕ) {Ek : Set E}
    (hvol_decay :
      μ Ek ≤
        ENNReal.ofReal
          (Real.rpow (1 - 1 / (((Module.finrank ℝ E : ℝ) + 1) ^ (2 : ℕ)))
            (((k * Module.finrank ℝ E : ℕ) : ℝ) / 2)) *
          μ (Metric.closedBall x0 R)) :
    Real.rpow (μ.real Ek / μ.real Q) (1 / (Module.finrank ℝ E : ℝ)) ≤
        Real.rpow (1 - 1 / (((Module.finrank ℝ E : ℝ) + 1) ^ (2 : ℕ))) ((k : ℝ) / 2) *
          Real.rpow
            (μ.real (Metric.closedBall x0 R) / μ.real Q)
            (1 / (Module.finrank ℝ E : ℝ)) ∧
      Real.rpow (1 - 1 / (((Module.finrank ℝ E : ℝ) + 1) ^ (2 : ℕ))) ((k : ℝ) / 2) *
          Real.rpow
            (μ.real (Metric.closedBall x0 R) / μ.real Q)
            (1 / (Module.finrank ℝ E : ℝ)) ≤
        (R / ρ) * Real.exp (-((k : ℝ) / (2 * (((Module.finrank ℝ E : ℝ) + 1) ^ (2 : ℕ))))) := by
  rcases hQ with ⟨hρ, xBar, hball⟩
  set s : ℝ := ((Module.finrank ℝ E : ℝ) + 1) ^ (2 : ℕ)
  set δ : ℝ := 1 - 1 / s
  set z : ℝ := 1 / (Module.finrank ℝ E : ℝ)
  set a : ℝ := (((k * Module.finrank ℝ E : ℕ) : ℝ) / 2)
  set ballR : Set E := Metric.closedBall x0 R
  have hdim_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hdim
  have hz_nonneg : 0 ≤ z := by
    positivity
  have hz_ne : z ≠ 0 := by
    dsimp [z]
    positivity
  have hs_ge_one : (1 : ℝ) ≤ s := by
    have hdim_nonneg : 0 ≤ (Module.finrank ℝ E : ℝ) := by
      exact_mod_cast Nat.zero_le (Module.finrank ℝ E)
    dsimp [s]
    nlinarith
  have hfrac_le_one : 1 / s ≤ 1 := by
    simpa using (one_div_le_one_div_of_le zero_lt_one hs_ge_one)
  have hδ_nonneg : 0 ≤ δ := by
    exact sub_nonneg.mpr hfrac_le_one
  have hballR_lt_top : μ ballR < ⊤ := by
    simpa [ballR] using (measure_closedBall_lt_top : μ (Metric.closedBall x0 R) < ⊤)
  have hdecay_finite :
      ENNReal.ofReal (Real.rpow δ a) * μ ballR ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hballR_lt_top.ne
  have hvol_decay_real :
      μ.real Ek ≤ Real.rpow δ a * μ.real ballR := by
    have htoReal := ENNReal.toReal_mono hdecay_finite hvol_decay
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal] at htoReal
    · simpa [Measure.real] using htoReal
    · exact Real.rpow_nonneg hδ_nonneg a
  have hδ_le_exp :
      δ ≤ Real.exp (-(1 / s)) := by
    change 1 - 1 / s ≤
      Real.exp (-(1 / s))
    simpa using Real.one_sub_le_exp_neg (1 / s)
  by_cases hQ_zero : μ.real Q = 0
  · constructor
    · have hzeroEk : Real.rpow (μ.real Ek / μ.real Q) z = 0 := by
        rw [hQ_zero, div_zero]
        exact Real.zero_rpow hz_ne
      have hzeroBall : Real.rpow (μ.real ballR / μ.real Q) z = 0 := by
        rw [hQ_zero, div_zero]
        exact Real.zero_rpow hz_ne
      rw [hzeroEk, hzeroBall, mul_zero]
    · have hzero : Real.rpow (μ.real ballR / μ.real Q) z = 0 := by
        rw [hQ_zero, div_zero]
        exact Real.zero_rpow hz_ne
      rw [hzero, mul_zero]
      positivity
  · have hQ_pos : 0 < μ.real Q :=
      lt_of_le_of_ne (by positivity) (Ne.symm hQ_zero)
    have hQ_finite : μ Q ≠ ⊤ := by
      have hQ_pos_toReal : 0 < (μ Q).toReal := by
        simpa [Measure.real] using hQ_pos
      rw [ENNReal.toReal_pos_iff] at hQ_pos_toReal
      exact hQ_pos_toReal.2.ne
    have hratio_le :
        μ.real Ek / μ.real Q ≤
          (Real.rpow δ a * μ.real ballR) / μ.real Q := by
      exact (div_le_div_iff_of_pos_right hQ_pos).2 hvol_decay_real
    have ha_mul : a * z = (k : ℝ) / 2 := by
      dsimp [a, z]
      rw [Nat.cast_mul]
      field_simp [hdim_ne]
    have hfirst :
        Real.rpow (μ.real Ek / μ.real Q) z ≤
          Real.rpow δ ((k : ℝ) / 2) * Real.rpow (μ.real ballR / μ.real Q) z := by
      have hmul_rpow :
          Real.rpow (Real.rpow δ a * (μ.real ballR / μ.real Q)) z =
            Real.rpow (Real.rpow δ a) z * Real.rpow (μ.real ballR / μ.real Q) z := by
        simpa using
          (Real.mul_rpow
            (Real.rpow_nonneg hδ_nonneg a)
            (by positivity : 0 ≤ μ.real ballR / μ.real Q))
      have hrpow_mul :
          Real.rpow (Real.rpow δ a) z = Real.rpow δ (a * z) := by
        simpa using (Real.rpow_mul hδ_nonneg a z).symm
      calc
        Real.rpow (μ.real Ek / μ.real Q) z ≤
            Real.rpow ((Real.rpow δ a * μ.real ballR) / μ.real Q) z := by
          exact Real.rpow_le_rpow (by positivity) hratio_le hz_nonneg
        _ = Real.rpow (Real.rpow δ a * (μ.real ballR / μ.real Q)) z := by
          rw [mul_div_assoc]
        _ = Real.rpow (Real.rpow δ a) z * Real.rpow (μ.real ballR / μ.real Q) z := hmul_rpow
        _ = Real.rpow δ (a * z) * Real.rpow (μ.real ballR / μ.real Q) z := by
          rw [hrpow_mul]
        _ = Real.rpow δ ((k : ℝ) / 2) * Real.rpow (μ.real ballR / μ.real Q) z := by
          rw [ha_mul]
    have hunit_pos : 0 < μ.real (Metric.ball (0 : E) 1) := by
      have hball_pos : 0 < μ (Metric.ball (0 : E) 1) :=
        Metric.measure_ball_pos μ 0 zero_lt_one
      have hball_lt_top : μ (Metric.ball (0 : E) 1) < ⊤ := by
        simpa using (measure_ball_lt_top : μ (Metric.ball (0 : E) 1) < ⊤)
      simpa only [measureReal_def] using ENNReal.toReal_pos hball_pos.ne' hball_lt_top.ne
    have hinner_pos : 0 < μ.real (Metric.ball xBar ρ) := by
      have hball_pos : 0 < μ (Metric.ball xBar ρ) :=
        Metric.measure_ball_pos μ xBar hρ
      have hball_lt_top : μ (Metric.ball xBar ρ) < ⊤ := by
        simpa using (measure_ball_lt_top : μ (Metric.ball xBar ρ) < ⊤)
      simpa only [measureReal_def] using ENNReal.toReal_pos hball_pos.ne' hball_lt_top.ne
    have hQ_lower : μ.real (Metric.ball xBar ρ) ≤ μ.real Q :=
      measureReal_mono hball hQ_finite
    have hratio_ball_le :
        μ.real ballR / μ.real Q ≤
          μ.real ballR / μ.real (Metric.ball xBar ρ) := by
      simpa [div_eq_mul_inv] using
        mul_le_mul_of_nonneg_left (inv_anti₀ hinner_pos hQ_lower) (by positivity)
    have hclosed_eq :
        μ.real ballR = R ^ Module.finrank ℝ E * μ.real (Metric.ball (0 : E) 1) := by
      simpa [ballR] using Measure.addHaar_real_closedBall μ x0 hR
    have hinner_eq :
        μ.real (Metric.ball xBar ρ) = ρ ^ Module.finrank ℝ E * μ.real (Metric.ball (0 : E) 1) := by
      simp only [measureReal_def]
      rw [Measure.addHaar_ball_of_pos μ xBar hρ,
        ENNReal.toReal_ofReal_mul _ _ (pow_nonneg hρ.le _)]
    have hratio_pow_le :
        μ.real ballR / μ.real Q ≤ (R / ρ) ^ (Module.finrank ℝ E : ℝ) := by
      calc
        μ.real ballR / μ.real Q ≤ μ.real ballR / μ.real (Metric.ball xBar ρ) := hratio_ball_le
        _ = (R / ρ) ^ (Module.finrank ℝ E : ℝ) := by
          rw [hclosed_eq, hinner_eq, Real.rpow_natCast, div_pow]
          field_simp [hunit_pos.ne', pow_ne_zero (Module.finrank ℝ E) hρ.ne']
    have hz_mul : (Module.finrank ℝ E : ℝ) * z = 1 := by
      dsimp [z]
      field_simp [hdim_ne]
    have hratio_root_le :
        Real.rpow (μ.real ballR / μ.real Q) z ≤ R / ρ := by
      have hrpow_pow :
          Real.rpow ((R / ρ) ^ (Module.finrank ℝ E : ℝ)) z = Real.rpow (R / ρ) ((Module.finrank ℝ E : ℝ) * z) := by
        simpa using
          (Real.rpow_mul (by positivity : 0 ≤ R / ρ) (Module.finrank ℝ E : ℝ) z).symm
      calc
        Real.rpow (μ.real ballR / μ.real Q) z ≤ Real.rpow ((R / ρ) ^ (Module.finrank ℝ E : ℝ)) z := by
          exact Real.rpow_le_rpow (by positivity) hratio_pow_le hz_nonneg
        _ = R / ρ := by
          rw [hrpow_pow, hz_mul]
          exact Real.rpow_one (R / ρ)
    have hgeom_le_exp :
        Real.rpow δ ((k : ℝ) / 2) ≤
          Real.exp (-((k : ℝ) / (2 * s))) := by
      have hexp_rpow :
          Real.rpow (Real.exp (-(1 / s))) ((k : ℝ) / 2) =
            Real.exp (-(1 / s) * ((k : ℝ) / 2)) := by
        simpa using
          (Real.exp_mul (-(1 / s)) ((k : ℝ) / 2)).symm
      calc
        Real.rpow δ ((k : ℝ) / 2) ≤
            Real.rpow (Real.exp (-(1 / s))) ((k : ℝ) / 2) := by
          exact Real.rpow_le_rpow hδ_nonneg hδ_le_exp (by positivity)
        _ = Real.exp (-((k : ℝ) / (2 * s))) := by
          rw [hexp_rpow]
          have hs_ne : s ≠ 0 := by
            positivity
          field_simp [hs_ne]
    refine ⟨hfirst, ?_⟩
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (mul_le_mul hratio_root_le hgeom_le_exp
        (Real.rpow_nonneg hδ_nonneg _)
        (by positivity : 0 ≤ R / ρ))

end
