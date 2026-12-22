/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! # Errors at dyadic scales

Power-law bounds for the increments between consecutive scales give
a convergent geometric sum. The estimates apply in any metric target.
-/

public section

open Filter Topology

namespace Real

/- Contributed by Xuanzhi Ren. -/
/-- The real logarithm of a natural power of two is the exponent times the logarithm of two. -/
lemma log_natCast_two_pow (k : ℕ) :
    Real.log ((2 ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 := by
  rw [Nat.cast_pow]
  exact Real.log_pow (2 : ℝ) k

variable {r α : ℝ}

theorem tendsto_div_two_pow_nhdsGT (hr : 0 < r) :
    Tendsto (fun n : ℕ => r / (2 : ℝ) ^ n) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => Set.mem_Ioi.mpr (by positivity)⟩
  simpa only [div_eq_mul_inv, ← inv_pow, mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).const_mul r

theorem div_two_pow_rpow (hr : 0 ≤ r) (α : ℝ) (n : ℕ) :
    (r / (2 : ℝ) ^ n) ^ α = r ^ α * ((2 : ℝ) ^ (-α)) ^ n := by
  rw [div_rpow hr (by positivity), div_eq_mul_inv, rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    inv_pow, rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2)]

theorem exists_dyadic_radius {s : ℝ} (hs : 0 < s) (hsr : s ≤ r) :
    ∃ n : ℕ, s ≤ r / (2 : ℝ) ^ n ∧ r / (2 : ℝ) ^ n < 2 * s := by
  have hr := hs.trans_le hsr
  obtain ⟨n, hlo, hhi⟩ := exists_nat_pow_near_of_lt_one (div_pos hs hr)
    ((div_le_one hr).mpr hsr) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  refine ⟨n, ?_, ?_⟩
  · simpa [div_eq_mul_inv, inv_pow, mul_comm] using (div_le_iff₀ hr).mp hhi
  · have h := (lt_div_iff₀ hr).mp hlo
    rw [pow_succ, one_div, inv_pow] at h
    rw [div_eq_mul_inv]
    linarith

end Real

namespace Metric

variable {Y : Type*} [PseudoMetricSpace Y] {f : ℕ → Y} {r α K : ℝ}

theorem dist_le_geometric_of_dyadic (hr : 0 < r)
    (h : ∀ n : ℕ, dist (f n) (f (n + 1)) ≤ K * (r / (2 : ℝ) ^ n) ^ α) (n : ℕ) :
    dist (f n) (f (n + 1)) ≤ K * r ^ α * ((2 : ℝ) ^ (-α)) ^ n := by
  simpa only [Real.div_two_pow_rpow hr.le, mul_assoc] using h n

/-- Tail estimate for a convergent sequence of dyadic approximations. -/
theorem dist_le_of_dyadic_steps (hr : 0 < r) (hα : 0 < α)
    (h : ∀ n : ℕ, dist (f n) (f (n + 1)) ≤ K * (r / (2 : ℝ) ^ n) ^ α)
    {x : Y} (hx : Tendsto f atTop (𝓝 x)) (n : ℕ) :
    dist (f n) x ≤ K * (r / (2 : ℝ) ^ n) ^ α / (1 - 2 ^ (-α)) := by
  rw [Real.div_two_pow_rpow hr.le, ← mul_assoc]
  exact dist_le_of_le_geometric_of_tendsto (r := (2 : ℝ) ^ (-α)) (C := K * r ^ α)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hα))
    (dist_le_geometric_of_dyadic hr h) hx n

/-- Compare two limits using approximations at the same scale. -/
theorem dist_le_of_approximations {x y a b : Y} {A B : ℝ}
    (hx : dist a x ≤ A) (hy : dist b y ≤ A) (hab : dist a b ≤ B) :
    dist x y ≤ 2 * A + B := by
  rw [dist_comm] at hx
  linarith [dist_triangle4 x a b y]

/-- Control on each annulus of radii gives convergence along *all* positive
radii. A convergent sequence of dyadic samples supplies the common limit. -/
theorem tendsto_of_comparable_scales {g : ℝ → Y} (hr : 0 < r) (hα : 0 < α)
    (h : ∀ t ∈ Set.Ioc (0 : ℝ) r, ∀ s ∈ Set.Icc (t / 2) t, dist (g s) (g t) ≤ K * t ^ α)
    {y : Y} (hy : Tendsto (fun n : ℕ => g (r / (2 : ℝ) ^ n)) atTop (𝓝 y)) :
    Tendsto g (𝓝[>] 0) (𝓝 y) := by
  let ρ := fun n : ℕ => r / (2 : ℝ) ^ n
  have hρ (n : ℕ) : ρ n ∈ Set.Ioc 0 r :=
    ⟨by unfold ρ; positivity, div_le_self hr.le (one_le_pow₀ (by norm_num))⟩
  have hk : Tendsto (fun n => K * ρ n ^ α) atTop (𝓝 0) := by
    simpa only [ρ, Real.div_two_pow_rpow hr.le, mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (by positivity : 0 ≤ (2 : ℝ) ^ (-α))
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hα))).const_mul
          (r ^ α)).const_mul K
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hk.eventually (gt_mem_nhds (half_pos hε))).and
      (Metric.tendsto_nhds.mp hy _ (half_pos hε)))
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds (hρ N).1).filter_mono nhdsWithin_le_nhds] with s hs hsN
  obtain ⟨n, hlo, hhi⟩ := Real.exists_dyadic_radius hs (le_of_lt hsN)
  have he : ρ N / (2 : ℝ) ^ n = ρ (N + n) := by
    simp only [ρ, pow_add, div_mul_eq_div_div]
  rw [he] at hlo hhi
  have hm := hN (N + n) (Nat.le_add_right N n)
  exact lt_of_le_of_lt (dist_triangle (g s) (g (ρ (N + n))) y)
    (add_halves ε ▸ add_lt_add
      ((h _ (hρ _) s ⟨by linarith, hlo⟩).trans_lt hm.1) hm.2)

variable [CompleteSpace Y] [Nonempty Y]

/-- The estimate to the limiting value holds at each radius without rounding
that radius to a fixed dyadic grid. -/
theorem tendsto_limUnder_of_comparable_scales {g : ℝ → Y}
    (hr : 0 < r) (hα : 0 < α)
    (h : ∀ t ∈ Set.Ioc (0 : ℝ) r, ∀ s ∈ Set.Icc (t / 2) t, dist (g s) (g t) ≤ K * t ^ α) :
    Tendsto g (𝓝[>] 0) (𝓝 (limUnder (𝓝[>] 0) g)) ∧
      dist (g r) (limUnder (𝓝[>] 0) g) ≤ K * r ^ α / (1 - 2 ^ (-α)) := by
  have hstep (n : ℕ) :
      dist (g (r / 2 ^ n)) (g (r / 2 ^ (n + 1))) ≤ K * (r / 2 ^ n) ^ α := by
    have hrn : r / 2 ^ n ∈ Set.Ioc (0 : ℝ) r :=
      ⟨by positivity, div_le_self hr.le (one_le_pow₀ (by norm_num))⟩
    rw [dist_comm, pow_succ, div_mul_eq_div_div]
    exact h _ hrn _ ⟨le_rfl, half_le_self hrn.1.le⟩
  let a (n : ℕ) := g (r / 2 ^ n)
  have hc : CauchySeq a := cauchySeq_of_le_geometric (r := (2 : ℝ) ^ (-α))
    (C := K * r ^ α)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hα))
    (dist_le_geometric_of_dyadic (f := a) hr hstep)
  have ht := tendsto_nhds_limUnder
    ⟨_, tendsto_of_comparable_scales hr hα h hc.tendsto_limUnder⟩
  refine ⟨ht, ?_⟩
  simpa only [a, pow_zero, div_one] using
    dist_le_of_dyadic_steps (f := a) hr hα hstep (ht.comp (Real.tendsto_div_two_pow_nhdsGT hr)) 0

end Metric
