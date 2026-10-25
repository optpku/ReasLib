/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

open scoped Topology

namespace Real

/-- Real powers converge pointwise on the closed unit interval to zero below one and to one at one. -/
theorem tendsto_pow_on_Icc_zero_one :
    ∀ x : {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1},
      Filter.Tendsto (fun n : ℕ => (x : ℝ) ^ n) Filter.atTop
        (𝓝 (if (x : ℝ) < 1 then 0 else 1)) := by
  intro x
  by_cases hx : (x : ℝ) < 1
  · have hxabs : |(x : ℝ)| < 1 :=
      by simpa only [abs_of_nonneg x.property.1] using hx
    simpa [hx] using
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := (x : ℝ)) hxabs)
  · have h_eq : (x : ℝ) = 1 :=
      eq_of_le_of_not_lt x.property.2 hx
    simp [h_eq]

/-- The iterated limits of real powers on the half-open unit interval disagree: the endpoint limits are one, while the pointwise limit is zero and has endpoint limit zero, not one. -/
theorem pow_iterated_limits_on_Ico_zero_one :
    (∀ n : ℕ,
      Filter.Tendsto (fun x : ℝ => x ^ n) (𝓝[Set.Ico (0 : ℝ) 1] (1 : ℝ))
        (𝓝 (1 : ℝ))) ∧
    (∀ x ∈ Set.Ico (0 : ℝ) 1,
      Filter.Tendsto (fun n : ℕ => x ^ n) Filter.atTop (𝓝 (0 : ℝ))) ∧
    (Filter.Tendsto (fun x : ℝ => (0 : ℝ)) (𝓝[Set.Ico (0 : ℝ) 1] (1 : ℝ))
        (𝓝 (0 : ℝ))) ∧
    (¬ Filter.Tendsto (fun x : ℝ => (0 : ℝ)) (𝓝[Set.Ico (0 : ℝ) 1] (1 : ℝ))
        (𝓝 (1 : ℝ))) := by
  refine And.intro ?h1 ?hrest
  · intro n
    have hcont :
        ContinuousWithinAt (fun x : ℝ => x ^ n) (Set.Ico (0 : ℝ) 1) (1 : ℝ) :=
      (continuousAt_pow (x := (1 : ℝ)) n).continuousWithinAt
    simpa using hcont.tendsto
  · refine And.intro ?h2 ?hrest2
    · intro x hx
      have hxabs : |x| < 1 :=
        by simpa only [abs_of_nonneg hx.1] using hx.2
      simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := x) hxabs)
    · refine And.intro ?h3 ?h4
      ·
        simpa using
          (tendsto_const_nhds :
            Filter.Tendsto (fun _ : ℝ => (0 : ℝ))
              (𝓝[Set.Ico (0 : ℝ) 1] (1 : ℝ)) (𝓝 (0 : ℝ)))
      · intro h
        have hEq : (0 : ℝ) = (1 : ℝ) :=
          tendsto_nhds_unique'
            (right_nhdsWithin_Ico_neBot (by norm_num : (0 : ℝ) < 1))
            tendsto_const_nhds h
        exact zero_ne_one hEq

/-- Real powers do not converge uniformly on the closed unit interval to their pointwise limit. -/
theorem not_tendstoUniformly_pow_on_Icc_zero_one :
    ¬ TendstoUniformly
      (fun (n : ℕ) (x : {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1}) => (x : ℝ) ^ n)
      (fun x => if (x : ℝ) < 1 then 0 else 1) Filter.atTop := by
  intro hU
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    ((Metric.tendstoUniformly_iff.1 hU) (1 / 2) (by norm_num))
  let t : ℝ := 1 / (2 * (N + 1 : ℝ))
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have ht : 0 < t := by dsimp [t]; positivity
  have hmul : (2 * (N + 1 : ℝ)) * t = 1 := by
    dsimp [t]
    field_simp
  have hNt : 0 ≤ (N : ℝ) * t := mul_nonneg hN0 ht.le
  have hx0 : 0 ≤ 1 - t := by nlinarith
  have hx1 : 1 - t < 1 := by linarith
  let x : {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1} := ⟨1 - t, hx0, hx1.le⟩
  have hpow := one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ 1 - t by linarith) N
  have hlarge : (1 / 2 : ℝ) < (1 - t) ^ N := by nlinarith
  have hsmall := hN N le_rfl x
  have habs : |(1 - t) ^ N| < (1 / 2 : ℝ) := by
    simpa [x, hx1, Real.dist_eq] using hsmall
  exact (not_lt_of_ge (abs_lt.1 habs).2.le) hlarge

/-- For a point of the closed unit interval and any natural index, the distance from zero to its quotient by the index is at most the reciprocal of the index. -/
lemma dist_zero_div_nat_le_one_div_nat
    (x : {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1}) (n : ℕ) :
    dist (0 : ℝ) ((x : ℝ) / (n : ℝ)) ≤ 1 / (n : ℝ) := by
  have hx : |(x : ℝ)| ≤ 1 :=
    by simpa only [abs_of_nonneg x.property.1] using x.property.2
  have hnnonneg : 0 ≤ (n : ℝ) := by
    exact_mod_cast (Nat.cast_nonneg n)
  have hdivle : |(x : ℝ)| / (n : ℝ) ≤ 1 / (n : ℝ) :=
    div_le_div_of_nonneg_right hx hnnonneg
  simpa [Real.dist_eq, abs_div, abs_of_nonneg hnnonneg] using hdivle

/-- Division by the natural index converges uniformly to zero on the closed unit interval. -/
theorem tendstoUniformly_div_nat_on_Icc_zero_one :
    TendstoUniformly
      (fun (n : ℕ) (x : {x : ℝ // x ∈ Set.Icc (0 : ℝ) 1}) => (x : ℝ) / (n : ℝ))
      (fun _ => (0 : ℝ)) Filter.atTop := by
  refine (Metric.tendstoUniformly_iff).2 ?_
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine Filter.eventually_atTop.2 ?_
  refine ⟨N + 1, ?_⟩
  intro n hn
  intro x
  have hdist :
      dist (0 : ℝ) ((x : ℝ) / (n : ℝ)) ≤ 1 / (n : ℝ) :=
    dist_zero_div_nat_le_one_div_nat x n
  have hNpos : (0 : ℝ) < (N + 1 : ℝ) := by
    exact_mod_cast (Nat.succ_pos N)
  have hle' : (N + 1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hn
  have hle : (1 / (n : ℝ)) ≤ 1 / (N + 1 : ℝ) :=
    one_div_le_one_div_of_le hNpos hle'
  have hlt : (1 / (n : ℝ)) < ε := lt_of_le_of_lt hle hN
  exact lt_of_le_of_lt hdist hlt

end Real
