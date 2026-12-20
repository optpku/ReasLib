/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Pointwise and uniform limits of real function sequences

Powers on the unit interval converge pointwise to zero below one and to
one at the endpoint. The convergence is nonuniform, and the endpoint limit
on the half-open interval depends on the order of the limits. Even powers
likewise converge nonuniformly on `[-1, 1]`, and converge uniformly to
zero on smaller symmetric closed intervals.

Division by the index gives uniform convergence to zero on the unit
interval. Sine perturbations of the identity converge uniformly by a
reciprocal-frequency error bound. Continuous cutoff ramps give a
discontinuous pointwise limit on the nonnegative ray, and bounded
reciprocal cutoffs have an unbounded pointwise limit on the unit interval.

## References

* Terence Tao, *Analysis II*, Section 3.2.
* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Sections 6.1 and 6.2.
-/

@[expose] public section

open Filter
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

/-- Even powers converge on the closed interval from minus one to one to one at both endpoints and zero elsewhere. -/
lemma tendsto_pow_even_on_Icc_neg_one_one :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      Tendsto (fun n : ℕ => x ^ (2 * n)) atTop
        (𝓝 (if x = 1 ∨ x = -1 then (1 : ℝ) else 0)) := by
  intro x hx
  by_cases h : x = 1 ∨ x = -1
  · have hconst : (fun n : ℕ => x ^ (2 * n)) = fun _ => (1 : ℝ) := by
      funext n
      rcases h with h1 | h2
      · simp [h1]
      · simp [h2, pow_mul]
    simp [h, hconst]
  · have hx_ne1 : x ≠ 1 := by
      intro h1
      exact h (Or.inl h1)
    have hx_ne_neg1 : x ≠ -1 := by
      intro h2
      exact h (Or.inr h2)
    have hx_lt1 : x < 1 := lt_of_le_of_ne hx.2 hx_ne1
    have hx_ne_neg1' : (-1 : ℝ) ≠ x := by
      intro h'
      apply hx_ne_neg1
      simpa [eq_comm] using h'
    have hx_gt_neg1 : -1 < x := lt_of_le_of_ne hx.1 hx_ne_neg1'
    have hx_abs : |x| < 1 := (abs_lt).2 ⟨hx_gt_neg1, hx_lt1⟩
    have hx2_nonneg : 0 ≤ x ^ 2 := by
      simpa [pow_two] using sq_nonneg x
    have hx2_lt1 : x ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one x).2 hx_abs
    have hpow : Tendsto (fun n : ℕ => (x ^ 2) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hx2_nonneg hx2_lt1
    have hpow' : Tendsto (fun n : ℕ => x ^ (2 * n)) atTop (𝓝 0) := by
      simpa [pow_mul] using hpow
    simpa [h] using hpow'

/-- For every natural index, some point strictly between minus one and one has its corresponding even power greater than one half. -/
private lemma exists_x_pow_even_ge_half (N : ℕ) :
    ∃ x ∈ Set.Ioo (-1 : ℝ) 1, x ^ (2 * N) > (1 / 2 : ℝ) := by
  let x : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 1)
  have hx_tendsto : Tendsto x atTop (𝓝 (1 : ℝ)) := by
    have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (1 : ℝ)) :=
      tendsto_const_nhds
    have h2 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h := h1.sub h2
    simpa [x] using h
  have hxpow_tendsto :
      Tendsto (fun k : ℕ => (x k) ^ (2 * N)) atTop (𝓝 (1 : ℝ)) := by
    have hcont : Continuous (fun t : ℝ => t ^ (2 * N)) := by
      simpa using (continuous_pow (n := 2 * N) : Continuous fun t : ℝ => t ^ (2 * N))
    have hcont_at : ContinuousAt (fun t : ℝ => t ^ (2 * N)) 1 :=
      hcont.continuousAt
    simpa [Function.comp, one_pow] using! hcont_at.tendsto.comp hx_tendsto
  have hmem : Set.Ioi (1 / 2 : ℝ) ∈ 𝓝 (1 : ℝ) := by
    refine isOpen_Ioi.mem_nhds ?_
    norm_num
  have h_event : ∀ᶠ k in atTop, (x k) ^ (2 * N) ∈ Set.Ioi (1 / 2 : ℝ) :=
    hxpow_tendsto.eventually_mem hmem
  rcases (eventually_atTop.1 h_event) with ⟨K, hK⟩
  refine ⟨x K, ?_, ?_⟩
  · have hpos : 0 < 1 / ((K : ℝ) + 1) := by
      have hk : 0 < (K : ℝ) + 1 := by nlinarith
      exact one_div_pos.mpr hk
    have hxlt : x K < 1 := by
      simpa [x] using (sub_lt_self (1 : ℝ) hpos)
    have hle : 1 / ((K : ℝ) + 1) ≤ (1 : ℝ) := by
      have hk : (1 : ℝ) ≤ (K : ℝ) + 1 := by nlinarith
      have hle' : (1 : ℝ) / ((K : ℝ) + 1) ≤ (1 : ℝ) / 1 :=
        one_div_le_one_div_of_le (by norm_num) hk
      simpa using hle'
    have hxnonneg : 0 ≤ x K := by
      have : (0 : ℝ) ≤ 1 - 1 / ((K : ℝ) + 1) := by linarith
      simpa [x] using this
    have hxgt_neg1 : -1 < x K := by linarith
    exact ⟨hxgt_neg1, hxlt⟩
  · have hK' : (x K) ^ (2 * N) ∈ Set.Ioi (1 / 2 : ℝ) := hK K (le_rfl)
    simpa [Set.mem_Ioi] using hK'

/-- Even powers do not converge uniformly on the closed interval from minus one to one to their pointwise limit. -/
lemma not_tendstoUniformly_pow_even_on_Icc_neg_one_one :
    ¬ TendstoUniformly
      (fun n : ℕ => fun x : {x // x ∈ Set.Icc (-1 : ℝ) 1} => (x : ℝ) ^ (2 * n))
      (fun x : {x // x ∈ Set.Icc (-1 : ℝ) 1} =>
        if (x : ℝ) = 1 ∨ (x : ℝ) = -1 then (1 : ℝ) else 0) atTop := by
  intro h
  have hε := eventually_atTop.1 ((Metric.tendstoUniformly_iff.1 h) (1 / 2 : ℝ) (by norm_num))
  rcases hε with ⟨N, hN⟩
  rcases exists_x_pow_even_ge_half N with ⟨x, hx, hxpow⟩
  have hxIcc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  let x' : {x // x ∈ Set.Icc (-1 : ℝ) 1} := ⟨x, hxIcc⟩
  have hxne1 : (x : ℝ) ≠ 1 := ne_of_lt hx.2
  have hxne_neg1 : (x : ℝ) ≠ -1 := ne_of_gt hx.1
  have hxg : (if (x' : ℝ) = 1 ∨ (x' : ℝ) = -1 then (1 : ℝ) else 0) = 0 := by
    have hxne1' : (x' : ℝ) ≠ 1 := by simpa using hxne1
    have hxne_neg1' : (x' : ℝ) ≠ -1 := by simpa using hxne_neg1
    have hnot : ¬ ((x' : ℝ) = 1 ∨ (x' : ℝ) = -1) := by
      intro h
      rcases h with h1 | h2
      · exact hxne1' h1
      · exact hxne_neg1' h2
    simp [hnot]
  have hbound : |(x : ℝ) ^ (2 * N)| < (1 / 2 : ℝ) := by
    simpa [hxg, Real.dist_eq, abs_sub_comm] using hN N (le_rfl) x'
  have hnonneg : 0 ≤ (x : ℝ) ^ (2 * N) := by
    have hx2_nonneg : 0 ≤ (x : ℝ) ^ 2 := by
      simpa [pow_two] using sq_nonneg (x : ℝ)
    have hpow_nonneg : 0 ≤ ((x : ℝ) ^ 2) ^ N := by
      exact pow_nonneg hx2_nonneg N
    simpa [pow_mul] using hpow_nonneg
  have hlt : (x : ℝ) ^ (2 * N) < (1 / 2 : ℝ) := by
    simpa [abs_of_nonneg hnonneg] using hbound
  linarith

/-- Even powers converge uniformly to zero on every symmetric closed interval with positive radius less than one. -/
lemma tendstoUniformly_pow_even_on_Icc {a : ℝ} (ha_pos : 0 < a)
    (ha_lt_one : a < 1) :
    TendstoUniformly
      (fun n : ℕ => fun x : {x // x ∈ Set.Icc (-a : ℝ) a} => (x : ℝ) ^ (2 * n))
      (fun _ => 0) atTop := by
  apply Metric.tendstoUniformly_iff.2
  intro ε hε
  have ha_abs : |a| < 1 := by
    have ha_nonneg : 0 ≤ a := le_of_lt ha_pos
    simpa [abs_of_nonneg ha_nonneg] using ha_lt_one
  have ha2_nonneg : 0 ≤ a ^ 2 := by
    simpa [pow_two] using sq_nonneg a
  have ha2_lt1 : a ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one a).2 ha_abs
  have hpow : Tendsto (fun n : ℕ => (a ^ 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one ha2_nonneg ha2_lt1
  have hpow' : Tendsto (fun n : ℕ => a ^ (2 * n)) atTop (𝓝 0) := by
    simpa [pow_mul] using hpow
  have hmem : Set.Iio ε ∈ 𝓝 (0 : ℝ) := by
    refine isOpen_Iio.mem_nhds ?_
    simpa using hε
  have h_event : ∀ᶠ n in atTop, a ^ (2 * n) ∈ Set.Iio ε :=
    hpow'.eventually_mem hmem
  rcases (eventually_atTop.1 h_event) with ⟨N, hN⟩
  refine eventually_atTop.2 ⟨N, ?_⟩
  intro n hn x
  have hN' : a ^ (2 * n) < ε := by
    have hmem' : a ^ (2 * n) ∈ Set.Iio ε := hN n hn
    simpa [Set.mem_Iio] using hmem'
  have hxabs : |(x : ℝ)| ≤ a := by
    have hx : (x : ℝ) ∈ Set.Icc (-a) a := x.property
    exact (abs_le).2 ⟨hx.1, hx.2⟩
  have hpowle : |(x : ℝ) ^ (2 * n)| ≤ a ^ (2 * n) := by
    have hpowle' : |(x : ℝ)| ^ (2 * n) ≤ a ^ (2 * n) :=
      pow_le_pow_left₀ (abs_nonneg _) hxabs (2 * n)
    simpa [abs_pow] using hpowle'
  have hlt : |(x : ℝ) ^ (2 * n)| < ε := lt_of_le_of_lt hpowle hN'
  simpa [Real.dist_eq, abs_sub_comm] using hlt

/-- The successor-index sine perturbations of the identity converge uniformly to the identity on the closed unit interval. -/
theorem tendstoUniformly_nat_mul_add_sin_div_nat :
    TendstoUniformly
      (fun n : ℕ => fun x : {x // x ∈ Set.Icc (0 : ℝ) 1} =>
        (((Nat.succ n : ℝ) * (x : ℝ) +
            Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ))) /
          (Nat.succ n : ℝ)))
      (fun x : {x // x ∈ Set.Icc (0 : ℝ) 1} => (x : ℝ)) atTop := by
  apply Metric.tendstoUniformly_iff.2
  intro ε hε
  rcases (exists_nat_one_div_lt (K := ℝ) hε) with ⟨N, hN⟩
  refine eventually_atTop.2 ⟨N, ?_⟩
  intro n hn x
  have hn1pos : 0 < (Nat.succ n : ℝ) := by
    exact_mod_cast (Nat.succ_pos n)
  have hn1ne : (Nat.succ n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero n)
  have hdiff :
      |(((Nat.succ n : ℝ) * (x : ℝ) +
            Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ))) /
          (Nat.succ n : ℝ) - (x : ℝ))|
        = |Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ))| / ((n : ℝ) + 1) := by
    have hdiff' :
        (((Nat.succ n : ℝ) * (x : ℝ) +
              Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ))) /
            (Nat.succ n : ℝ) - (x : ℝ))
          = Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ)) /
            (Nat.succ n : ℝ) := by
      field_simp [hn1ne]
      ring
    have hn1pos' : 0 < ((n : ℝ) + 1) := by
      simpa using hn1pos
    calc
      |(((Nat.succ n : ℝ) * (x : ℝ) +
            Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ))) /
          (Nat.succ n : ℝ) - (x : ℝ))|
          = |Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ)) /
              (Nat.succ n : ℝ)| := by
            simpa using congrArg abs hdiff'
      _ = |Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ))| /
            |(Nat.succ n : ℝ)| := by
            simp [abs_div]
      _ = |Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ))| / |((n : ℝ) + 1)| := by
            simp [Nat.cast_succ]
      _ = |Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ))| / ((n : ℝ) + 1) := by
            simp [abs_of_pos hn1pos']
  have hsinle :
      |Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ))| ≤ (1 : ℝ) := by
    simpa using
      (Real.abs_sin_le_one ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ)))
  have hbound :
      |(((Nat.succ n : ℝ) * (x : ℝ) +
            Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ))) /
          (Nat.succ n : ℝ) - (x : ℝ))|
        ≤ 1 / (Nat.succ n : ℝ) := by
    have hinv_nonneg : 0 ≤ (Nat.succ n : ℝ)⁻¹ := by
      exact inv_nonneg.mpr (le_of_lt hn1pos)
    have hmul :
        |Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ))| *
            (Nat.succ n : ℝ)⁻¹ ≤
          (1 : ℝ) * (Nat.succ n : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hsinle hinv_nonneg
    have hdiv :
        |Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ))| /
            (Nat.succ n : ℝ) ≤
          1 / (Nat.succ n : ℝ) := by
      simpa [div_eq_mul_inv] using hmul
    have hdiv' :
        |Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ))| /
            ((n : ℝ) + 1) ≤
          1 / ((n : ℝ) + 1) := by
      simpa [Nat.cast_succ] using hdiv
    calc
      |(((Nat.succ n : ℝ) * (x : ℝ) +
            Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ))) /
          (Nat.succ n : ℝ) - (x : ℝ))|
          = |Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ))| / ((n : ℝ) + 1) := hdiff
      _ ≤ 1 / ((n : ℝ) + 1) := hdiv'
      _ = 1 / (Nat.succ n : ℝ) := by
        simp [Nat.cast_succ]
  have hmono :
      1 / (Nat.succ n : ℝ) ≤ 1 / (Nat.succ N : ℝ) := by
    have hle : (Nat.succ N : ℝ) ≤ (Nat.succ n : ℝ) := by
      exact_mod_cast (Nat.succ_le_succ hn)
    have hNpos : 0 < (Nat.succ N : ℝ) := by
      exact_mod_cast (Nat.succ_pos N)
    exact one_div_le_one_div_of_le hNpos hle
  have hbound' :
      |(((Nat.succ n : ℝ) * (x : ℝ) +
            Real.sin ((Nat.succ n : ℝ) * (x : ℝ) ^ (2 : ℕ))) /
          (Nat.succ n : ℝ) - (x : ℝ))|
        ≤ 1 / (Nat.succ N : ℝ) := by
    exact le_trans hbound hmono
  simpa only [Real.dist_eq, abs_sub_comm] using
    (lt_of_le_of_lt hbound' (by simpa using hN))

end Real

section

open Filter
open scoped Topology BigOperators

noncomputable section

namespace Real

/-- At stage `n`, the ramp equals `1 - (n + 1) * x` below `1 / (n + 1)` and zero at and above that cutoff. -/
def rampCutoffSeq (n : ℕ) (x : ℝ) : ℝ :=
  if x < (1 : ℝ) / (Nat.succ n) then 1 - (Nat.succ n : ℝ) * x else 0

/-- The spike at zero is one at zero and zero at every other real point. -/
def zeroSpike (x : ℝ) : ℝ :=
  if x = 0 then 1 else 0

/-- Each cutoff ramp is continuous on the real line. -/
lemma continuous_rampCutoffSeq (n : ℕ) :
    Continuous fun x : ℝ => rampCutoffSeq n x := by
  classical
  have h_boundary :
      ∀ x ∈ frontier {x : ℝ | x < (1 : ℝ) / (Nat.succ n)},
        (1 - (Nat.succ n : ℝ) * x) = 0 := by
    intro x hx
    have hx' : x = (1 : ℝ) / (Nat.succ n) := by
      have hx' : x ∈ frontier (Set.Iio ((1 : ℝ) / (Nat.succ n))) := by
        simpa [Set.Iio] using hx
      simpa [frontier_Iio] using hx'
    subst hx'
    have hne : (↑n + 1 : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.succ_ne_zero n)
    simp [hne]
  have hf : Continuous fun x : ℝ => 1 - (Nat.succ n : ℝ) * x := by
    fun_prop
  have hg : Continuous fun _x : ℝ => (0 : ℝ) := continuous_const
  simpa [rampCutoffSeq] using
    (Continuous.if (p := fun x : ℝ => x < (1 : ℝ) / (Nat.succ n))
      (f := fun x : ℝ => 1 - (Nat.succ n : ℝ) * x)
      (g := fun _x : ℝ => (0 : ℝ))
      h_boundary hf hg)

/-- At each positive argument the cutoff ramps converge to zero. -/
lemma tendsto_rampCutoffSeq_of_pos {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => rampCutoffSeq n x) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hx
  have h_eventually : ∀ᶠ n in atTop, rampCutoffSeq n x = 0 := by
    refine (eventually_atTop.2 ?_)
    refine ⟨N, ?_⟩
    intro n hn
    have hpos : (0 : ℝ) < (Nat.succ N : ℝ) := by
      exact_mod_cast (Nat.succ_pos N)
    have hle : (Nat.succ N : ℝ) ≤ (Nat.succ n : ℝ) := by
      exact_mod_cast (Nat.succ_le_succ hn)
    have hdiv : 1 / (Nat.succ n : ℝ) ≤ 1 / (Nat.succ N : ℝ) :=
      one_div_le_one_div_of_le hpos hle
    have hxge : 1 / (Nat.succ n : ℝ) ≤ x := by
      refine le_trans hdiv ?_
      exact le_of_lt (by simpa using hN)
    have hxlt : ¬ x < (1 : ℝ) / (Nat.succ n) := by
      exact not_lt.mpr hxge
    have hxlt' : ¬ x < (↑n + 1 : ℝ)⁻¹ := by
      simpa using hxlt
    have himp : x < (↑n + 1 : ℝ)⁻¹ → 1 - (↑n + 1 : ℝ) * x = 0 := by
      intro hx
      exact (hxlt' hx).elim
    simpa [rampCutoffSeq] using himp
  refine (tendsto_congr' h_eventually).2 ?_
  simp

/-- At zero the cutoff ramps converge to one. -/
lemma tendsto_rampCutoffSeq_zero :
    Tendsto (fun n : ℕ => rampCutoffSeq n 0) atTop (𝓝 1) := by
  have h_eq : ∀ n : ℕ, rampCutoffSeq n 0 = (1 : ℝ) := by
    intro n
    have hpos : (0 : ℝ) < (1 : ℝ) / (Nat.succ n : ℝ) := by
      have hpos' : (0 : ℝ) < (Nat.succ n : ℝ) := by
        exact_mod_cast (Nat.succ_pos n)
      exact one_div_pos.mpr hpos'
    unfold rampCutoffSeq
    split_ifs
    · simp
  refine (tendsto_congr h_eq).2 ?_
  simp

/-- The spike at zero is discontinuous at zero. -/
theorem not_continuousAt_zeroSpike :
    ¬ ContinuousAt zeroSpike 0 := by
  intro hcont
  have hseq :
      Tendsto (fun n : ℕ => (1 : ℝ) / (Nat.succ n)) atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim :
      Tendsto (fun n : ℕ => zeroSpike ((1 : ℝ) / (Nat.succ n)))
        atTop (𝓝 (zeroSpike 0)) :=
    hcont.tendsto.comp hseq
  have hlim0 :
      Tendsto (fun n : ℕ => zeroSpike ((1 : ℝ) / (Nat.succ n)))
        atTop (𝓝 (0 : ℝ)) := by
    have h_eq :
        ∀ n : ℕ, zeroSpike ((1 : ℝ) / (Nat.succ n)) = (0 : ℝ) := by
      intro n
      have hne' : (Nat.succ n : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.succ_ne_zero n)
      have hne : (1 : ℝ) / (Nat.succ n : ℝ) ≠ 0 := by
        exact one_div_ne_zero hne'
      unfold zeroSpike
      exact ite_eq_right hne
    refine (tendsto_congr h_eq).2 ?_
    simp
  have h_eq : zeroSpike 0 = (0 : ℝ) :=
    tendsto_nhds_unique hlim hlim0
  simp [zeroSpike] at h_eq

/-- On the nonnegative real axis the cutoff ramps converge pointwise to the spike at zero, which is discontinuous there. -/
theorem rampCutoffSeq_pointwise_discontinuous :
    (Tendsto (fun n : ℕ => rampCutoffSeq n 0) atTop
        (𝓝 (zeroSpike 0)))
    ∧ (∀ x > 0,
        Tendsto (fun n : ℕ => rampCutoffSeq n x) atTop
      (𝓝 (zeroSpike x)))
    ∧ ¬ ContinuousAt zeroSpike 0 := by
  refine ⟨?_, ?_, not_continuousAt_zeroSpike⟩
  · simpa [zeroSpike] using tendsto_rampCutoffSeq_zero
  · intro x hx
    simpa [zeroSpike, ne_of_gt hx] using tendsto_rampCutoffSeq_of_pos hx

/-- The absolute error of the sine perturbation of the identity is bounded by the reciprocal of its positive frequency. -/
lemma abs_sinePerturbation_sub_id_le (n : ℕ) (x : ℝ) :
    |(((Nat.succ n : ℝ) * x + Real.sin ((Nat.succ n : ℝ) * x ^ 2)) /
        (Nat.succ n : ℝ) - x)|
      ≤ 1 / (Nat.succ n : ℝ) := by
  have hnpos : 0 < (Nat.succ n : ℝ) := by
    exact_mod_cast (Nat.succ_pos n)
  have hnne : (Nat.succ n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero n)
  have hdiff :
      (((Nat.succ n : ℝ) * x + Real.sin ((Nat.succ n : ℝ) * x ^ 2)) /
          (Nat.succ n : ℝ) - x)
        = Real.sin ((Nat.succ n : ℝ) * x ^ 2) / (Nat.succ n : ℝ) := by
    field_simp [hnne]
    ring
  have hsinle :
      |Real.sin ((Nat.succ n : ℝ) * x ^ 2)| ≤ (1 : ℝ) := by
    simpa using
      (Real.abs_sin_le_one ((Nat.succ n : ℝ) * x ^ 2))
  have hinv_nonneg : 0 ≤ (Nat.succ n : ℝ)⁻¹ := by
    exact inv_nonneg.mpr (le_of_lt hnpos)
  have hmul :
      |Real.sin ((Nat.succ n : ℝ) * x ^ 2)| * (Nat.succ n : ℝ)⁻¹ ≤
        (1 : ℝ) * (Nat.succ n : ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_right hsinle hinv_nonneg
  have hdiv :
      |Real.sin ((Nat.succ n : ℝ) * x ^ 2)| / (Nat.succ n : ℝ) ≤
        1 / (Nat.succ n : ℝ) := by
    simpa [div_eq_mul_inv] using hmul
  calc
    |(((Nat.succ n : ℝ) * x + Real.sin ((Nat.succ n : ℝ) * x ^ 2)) /
          (Nat.succ n : ℝ) - x)|
        = |Real.sin ((Nat.succ n : ℝ) * x ^ 2) / (Nat.succ n : ℝ)| := by
          simpa using congrArg abs hdiff
    _ = |Real.sin ((Nat.succ n : ℝ) * x ^ 2)| / (Nat.succ n : ℝ) := by
          have hnonneg : 0 ≤ (Nat.succ n : ℝ) := le_of_lt hnpos
          rw [abs_div, abs_of_nonneg hnonneg]
    _ ≤ 1 / (Nat.succ n : ℝ) := hdiv

/-- The sine perturbations of the identity converge uniformly to the identity on the unit interval. -/
lemma tendstoUniformlyOn_sinePerturbation_Icc_zero_one :
    TendstoUniformlyOn
      (fun n : ℕ => fun x : ℝ =>
        ((Nat.succ n : ℝ) * x + Real.sin ((Nat.succ n : ℝ) * x ^ 2)) /
          (Nat.succ n : ℝ))
      (fun x : ℝ => x) atTop (Set.Icc (0 : ℝ) 1) := by
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  exact Real.tendstoUniformly_nat_mul_add_sin_div_nat

/-- The reciprocal cutoff equals `1 / x` at and above `1 / (n + 1)` and equals `n + 1` below that cutoff. -/
def reciprocalCutoffSeq (n : ℕ) (x : ℝ) : ℝ :=
  if x < (1 : ℝ) / (Nat.succ n) then 0 else 1 / x

/-- The reciprocal cutoff limit is zero at zero and is `1 / x` at every other real point. -/
def reciprocalCutoffLimit (x : ℝ) : ℝ :=
  if x = 0 then 0 else 1 / x

/-- On the unit interval the absolute value of each reciprocal cutoff is at most `n + 1`. -/
lemma abs_reciprocalCutoffSeq_le (n : ℕ) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, |reciprocalCutoffSeq n x| ≤ (Nat.succ n : ℝ) := by
  intro x hx
  by_cases hxlt : x < (1 : ℝ) / (Nat.succ n)
  · have hxlt' : x < (↑n + 1 : ℝ)⁻¹ := by
      simpa using hxlt
    have hnonneg : (0 : ℝ) ≤ (Nat.succ n : ℝ) := by
      exact_mod_cast (Nat.zero_le (Nat.succ n))
    simpa [reciprocalCutoffSeq, hxlt'] using hnonneg
  · have hxge : (1 : ℝ) / (Nat.succ n) ≤ x := not_lt.mp hxlt
    have hNpos : (0 : ℝ) < (Nat.succ n : ℝ) := by
      exact_mod_cast (Nat.succ_pos n)
    have hpos : (0 : ℝ) < (1 : ℝ) / (Nat.succ n : ℝ) :=
      one_div_pos.mpr hNpos
    have hxpos : 0 < x := lt_of_lt_of_le hpos hxge
    have hdiv :
        1 / x ≤ (1 : ℝ) / ((1 : ℝ) / (Nat.succ n : ℝ)) :=
      one_div_le_one_div_of_le hpos hxge
    have hne : (Nat.succ n : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.succ_ne_zero n)
    have hcalc :
        (1 : ℝ) / ((1 : ℝ) / (Nat.succ n : ℝ)) = (Nat.succ n : ℝ) := by
      field_simp [hne]
    have hdiv' : 1 / x ≤ (Nat.succ n : ℝ) := by
      simpa [hcalc] using hdiv
    have habs : |x|⁻¹ ≤ (Nat.succ n : ℝ) := by
      simpa [abs_of_pos hxpos] using hdiv'
    have hxlt' : ¬ x < (↑n + 1 : ℝ)⁻¹ := by
      simpa using hxlt
    simpa [reciprocalCutoffSeq, hxlt'] using habs

/-- The reciprocal cutoffs converge pointwise to the reciprocal cutoff limit on the unit interval. -/
lemma tendsto_reciprocalCutoffSeq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => reciprocalCutoffSeq n x) atTop (𝓝 (reciprocalCutoffLimit x)) := by
  by_cases hx0 : x = 0
  · subst hx0
    have h_eq : ∀ n : ℕ, reciprocalCutoffSeq n 0 = (0 : ℝ) := by
      intro n
      simp [reciprocalCutoffSeq]
    refine (tendsto_congr h_eq).2 ?_
    simp [reciprocalCutoffLimit]
  · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hxpos
    have h_eventually : ∀ᶠ n in atTop, reciprocalCutoffSeq n x = 1 / x := by
      refine (eventually_atTop.2 ?_)
      refine ⟨N, ?_⟩
      intro n hn
      have hpos : (0 : ℝ) < (Nat.succ N : ℝ) := by
        exact_mod_cast (Nat.succ_pos N)
      have hle : (Nat.succ N : ℝ) ≤ (Nat.succ n : ℝ) := by
        exact_mod_cast (Nat.succ_le_succ hn)
      have hdiv : 1 / (Nat.succ n : ℝ) ≤ 1 / (Nat.succ N : ℝ) :=
        one_div_le_one_div_of_le hpos hle
      have hxge : 1 / (Nat.succ n : ℝ) ≤ x := by
        refine le_trans hdiv ?_
        exact le_of_lt (by simpa using hN)
      have hxlt : ¬ x < (1 : ℝ) / (Nat.succ n) := not_lt.mpr hxge
      have hxlt' : ¬ x < (↑n + 1 : ℝ)⁻¹ := by
        simpa using hxlt
      simp [reciprocalCutoffSeq, hxlt']
    refine (tendsto_congr' h_eventually).2 ?_
    simp [reciprocalCutoffLimit, hx0]

/-- The reciprocal cutoff limit has no absolute bound on the unit interval. -/
theorem reciprocalCutoffLimit_unbounded :
    ¬ ∃ C : ℝ, ∀ x ∈ Set.Icc (0 : ℝ) 1, |reciprocalCutoffLimit x| ≤ C := by
  intro hC
  rcases hC with ⟨C, hC⟩
  have hCnonneg : 0 ≤ C := by
    have h0 := hC 0 (by simp)
    simpa [reciprocalCutoffLimit] using h0
  have hCpos : (0 : ℝ) < C + 1 := by linarith
  set x : ℝ := (1 : ℝ) / (C + 1)
  have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · have hCnonneg' : (0 : ℝ) ≤ C + 1 := by linarith
      exact one_div_nonneg.mpr hCnonneg'
    · have hle : (1 : ℝ) ≤ C + 1 := by linarith
      have hpos : (0 : ℝ) < (1 : ℝ) := by norm_num
      have hdiv : (1 : ℝ) / (C + 1) ≤ (1 : ℝ) / (1 : ℝ) :=
        one_div_le_one_div_of_le hpos hle
      simpa [x] using hdiv
  have hCne : (C + 1 : ℝ) ≠ 0 := by
    exact ne_of_gt hCpos
  have hxne : x ≠ 0 := by
    dsimp [x]
    exact one_div_ne_zero hCne
  have hcalc : (1 : ℝ) / x = C + 1 := by
    dsimp [x]
    field_simp [hCne]
  have habs : |reciprocalCutoffLimit x| = C + 1 := by
    have hxnonneg : (0 : ℝ) ≤ C + 1 := by linarith
    calc
      |reciprocalCutoffLimit x| = |1 / x| := by
        simp [reciprocalCutoffLimit, hxne]
      _ = |C + 1| := by simp [hcalc]
      _ = C + 1 := by simp [abs_of_nonneg hxnonneg]
  have hbound := hC x hxIcc
  have hcontr : (C + 1 : ℝ) ≤ C := by
    simpa [habs] using hbound
  linarith

end Real

end

end
