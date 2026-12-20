/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.SpecialFunctions.AlternatingHarmonic

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.PSeries

/-!
# Logarithmic power series

On `(0, 2)`, the real logarithm equals its summable power series centered
at one. The module also gives the expansion of `-log (1 - r)` for `0 < r < 1`
and proves divergence of the centered series beyond radius one.

For the related series with terms `x^(n + 1) / (n + 1)`, convergence is
absolute for `|x| < 1` and conditional at `x = -1`. The series diverges
at `x = 1` and for `|x| > 1`.

## References

* Terence Tao, *Analysis II*, Sections 3.6 and 4.5.
* Jiří Lebl, *Basic Analysis I: Introduction to Real Analysis*, Section 2.6.
-/

@[expose] public section

open scoped Topology

namespace Real

/-- For `0 < r < 1`, the logarithm `-log (1 - r)` equals the power series
`∑' n, r ^ (n + 1) / (n + 1)`. -/
theorem log_one_sub_eq_tsum_power_div
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    -Real.log (1 - r) = ∑' n : ℕ, r ^ (n + 1) / (n + 1) := by
  have hsum : HasSum (fun n : ℕ => r ^ (n + 1) / (n + 1)) (-Real.log (1 - r)) := by
    have hr_abs : |r| < 1 := by simpa [abs_of_pos hr0] using hr1
    simpa using (Real.hasSum_pow_div_log_of_abs_lt_one hr_abs)
  exact hsum.tsum_eq.symm

/-- The centered logarithm-series term equals the negative power of one minus its argument
divided by its degree. -/
private lemma logSeries_term_rewrite_center_one (x : ℝ) (n : ℕ) :
    ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (x - 1) ^ (n + 1) =
      -((1 - x) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by
  let d : ℝ := ((n + 1 : ℕ) : ℝ)
  let p : ℝ := (x - 1) ^ (n + 1)
  have hbase : (1 - x) ^ (n + 1) = (-1 : ℝ) ^ (n + 1) * p := by
    dsimp [p]
    have hsub : 1 - x = (-1 : ℝ) * (x - 1) := by ring
    rw [hsub, mul_pow]
  calc
    ((-1 : ℝ) ^ n / d) * p = (((-1 : ℝ) ^ n) * p) / d := by ring
    _ = ((-((-1 : ℝ) ^ (n + 1))) * p) / d := by
      congr 1
      simp [pow_succ]
    _ = -(((-1 : ℝ) ^ (n + 1) * p) / d) := by ring
    _ = -((1 - x) ^ (n + 1) / d) := by rw [hbase]
    _ = -((1 - x) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) := by rfl

/-- On the interval `(0, 2)`, the logarithm equals its power series centered at one,
and this series is summable. -/
lemma log_eq_tsum_center_one_and_summable
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 2) :
    (Real.log x = ∑' n : ℕ,
      ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (x - 1) ^ (n + 1)) ∧
    Summable (fun n : ℕ =>
      ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (x - 1) ^ (n + 1)) := by
  rcases hx with ⟨hx0, hx2⟩
  let u : ℝ := 1 - x
  have hu_abs : |u| < 1 := by
    have hu_left : -1 < u := by
      dsimp [u]
      linarith
    have hu_right : u < 1 := by
      dsimp [u]
      linarith
    exact (abs_lt).2 ⟨hu_left, hu_right⟩
  have hHasSum := Real.hasSum_pow_div_log_of_abs_lt_one hu_abs
  have hHasSumNeg : HasSum (fun n : ℕ => -(u ^ (n + 1) / ((n : ℝ) + 1))) (Real.log (1 - u)) := by
    simpa using hHasSum.mul_left (-1 : ℝ)
  have hHasSumCenter :
      HasSum (fun n : ℕ =>
        ((-1 : ℝ) ^ n / ((n : ℝ) + 1)) * (x - 1) ^ (n + 1)) (Real.log (1 - u)) := by
    refine hHasSumNeg.congr_fun ?_
    intro n
    dsimp [u]
    simpa [Nat.cast_add, Nat.cast_one] using
      logSeries_term_rewrite_center_one x n
  have hHasSumCenter' :
      HasSum (fun n : ℕ =>
        ((-1 : ℝ) ^ n / ((n : ℝ) + 1)) * (x - 1) ^ (n + 1)) (Real.log x) := by
    simpa [u] using hHasSumCenter
  refine ⟨?_, ?_⟩
  · simpa [Nat.cast_add, Nat.cast_one] using hHasSumCenter'.tsum_eq.symm
  · simpa [Nat.cast_add, Nat.cast_one] using hHasSumCenter'.summable

/-- The logarithm power series centered at one is not summable when the distance from one
exceeds one. -/
lemma not_summable_logSeries_of_one_lt_abs_sub_one
    {x : ℝ} (hx : 1 < |x - 1|) :
    ¬Summable (fun n : ℕ =>
      ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (x - 1) ^ (n + 1)) := by
  let f : ℕ → ℝ := fun n =>
    ((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (x - 1) ^ (n + 1)
  intro hs
  have hsNorm : Summable (fun n : ℕ => ‖f n‖) := by
    simpa only [Real.norm_eq_abs] using hs.abs
  have hle : ∀ n : ℕ, (1 / ((n + 1 : ℕ) : ℝ)) ≤ ‖f n‖ := by
    intro n
    have hd : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hden : (1 / ((n + 1 : ℕ) : ℝ)) = (1 / |((n + 1 : ℕ) : ℝ)|) := by
      rw [abs_of_pos hd]
    have hpow : (1 : ℝ) ≤ |x - 1| ^ (n + 1) := by
      have hbase : (1 : ℝ) ≤ |x - 1| := le_of_lt hx
      have hpow' :=
        pow_le_pow_left₀ (a := (1 : ℝ)) (b := |x - 1|) (by positivity) hbase (n + 1)
      simpa using hpow'
    have hAbsTerm :
        |(((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (x - 1) ^ (n + 1))| =
          (1 / |((n + 1 : ℕ) : ℝ)|) * |x - 1| ^ (n + 1) := by
      calc
        |(((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (x - 1) ^ (n + 1))|
            = |(-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)| * |(x - 1) ^ (n + 1)| := by
                rw [abs_mul]
        _ = (|(-1 : ℝ)| ^ n / |((n + 1 : ℕ) : ℝ)|) * |x - 1| ^ (n + 1) := by
                rw [abs_div, abs_pow, abs_pow]
        _ = (1 / |((n + 1 : ℕ) : ℝ)|) * |x - 1| ^ (n + 1) := by
                have h1 : |(-1 : ℝ)| ^ n = 1 := by simp
                rw [h1]
    have hnorm_eq :
        ‖f n‖ = |(((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (x - 1) ^ (n + 1))| := by
      dsimp [f]
    calc
      (1 / ((n + 1 : ℕ) : ℝ)) = (1 / |((n + 1 : ℕ) : ℝ)|) := hden
      _ = (1 / |((n + 1 : ℕ) : ℝ)|) * 1 := by ring
      _ ≤ (1 / |((n + 1 : ℕ) : ℝ)|) * |x - 1| ^ (n + 1) := by
            have hnonneg : 0 ≤ (1 / |((n + 1 : ℕ) : ℝ)|) := by positivity
            exact mul_le_mul_of_nonneg_left hpow hnonneg
      _ = |(((-1 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ)) * (x - 1) ^ (n + 1))| := by
            rw [hAbsTerm]
      _ = ‖f n‖ := by
            exact hnorm_eq.symm
  have hsHarmShift : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
    Summable.of_nonneg_of_le
      (fun n : ℕ => by positivity)
      hle
      hsNorm
  have hsHarm : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) :=
    (summable_nat_add_iff 1).1 (by
      simpa [Nat.cast_add, Nat.cast_one, add_comm, add_left_comm, add_assoc] using hsHarmShift)
  exact Real.not_summable_one_div_natCast hsHarm

/-- The series with terms `x^(n + 1) / (n + 1)` converges absolutely for `|x| < 1`,
converges conditionally at `x = -1`, and diverges at `x = 1` and for `|x| > 1`. -/
lemma harmonic_power_series_behavior (x : ℝ) :
    (|x| < 1 →
        Summable (L := SummationFilter.conditional ℕ)
          (fun n : ℕ => x ^ (n + 1) / (n + 1)) ∧
          Summable (L := SummationFilter.conditional ℕ)
            (fun n : ℕ => ‖x ^ (n + 1) / (n + 1)‖)) ∧
      Summable (L := SummationFilter.conditional ℕ)
        (fun n : ℕ => (-1 : ℝ) ^ (n + 1) / (n + 1)) ∧
      ¬ Summable (L := SummationFilter.unconditional ℕ)
          (fun n : ℕ => ‖(-1 : ℝ) ^ (n + 1) / (n + 1)‖) ∧
      ¬ Summable (L := SummationFilter.conditional ℕ)
          (fun n : ℕ => (1 : ℝ) ^ (n + 1) / (n + 1)) ∧
      (1 < |x| →
        ¬ Summable (L := SummationFilter.conditional ℕ)
            (fun n : ℕ => x ^ (n + 1) / (n + 1))) := by
  classical
  -- partial sums over initial segments form a cofinal sequence of finsets
  have h_range_tendsto :
      Filter.Tendsto (fun n : ℕ => Finset.range n)
        Filter.atTop (Filter.atTop : Filter (Finset ℕ)) := by
    refine Filter.tendsto_atTop.2 ?_
    intro s
    refine Filter.mem_atTop_sets.2 ?_
    refine ⟨s.sup id + 1, ?_⟩
    intro n hn
    have hsubset : s ⊆ Finset.range (s.sup id + 1) := by
      intro x hx
      have hx_le : x ≤ s.sup id := Finset.le_sup (f := id) (by exact hx)
      exact Finset.mem_range.2 (lt_of_le_of_lt hx_le (Nat.lt_succ_self _))
    have hsubset' : Finset.range (s.sup id + 1) ⊆ Finset.range n := by
      intro x hx
      have hx_lt : x < s.sup id + 1 := Finset.mem_range.mp hx
      exact Finset.mem_range.mpr (lt_of_lt_of_le hx_lt hn)
    exact hsubset.trans hsubset'
  have h_cond_le_uncond :
      (SummationFilter.conditional ℕ).filter ≤
        (SummationFilter.unconditional ℕ).filter := by
    calc
      (SummationFilter.conditional ℕ).filter
          = Filter.map Finset.range Filter.atTop :=
        SummationFilter.conditional_filter_eq_map_range
      _ ≤ (Filter.atTop : Filter (Finset ℕ)) := h_range_tendsto
      _ = (SummationFilter.unconditional ℕ).filter :=
        (SummationFilter.unconditional_filter (β := ℕ)).symm
  constructor
  · intro hx
    have hgeom : Summable fun n : ℕ => |x| ^ n :=
      summable_geometric_of_abs_lt_one (by simpa using hx)
    have hgeom' : Summable fun n : ℕ => |x| ^ (n + 1) := by
      simpa [pow_succ, mul_comm] using hgeom.mul_left |x|
    have hbound :
        ∀ n : ℕ, ‖x ^ (n + 1) / (n + 1)‖ ≤ |x| ^ (n + 1) := by
      intro n
      have hpos : 0 < (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos _
      have hpos' : 0 ≤ |x| ^ (n + 1) := by positivity
      have hle : |x| ^ (n + 1) ≤ |x| ^ (n + 1) * (n + 1 : ℝ) := by
        have hge : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
        have := mul_le_mul_of_nonneg_left hge hpos'
        simpa [one_mul] using this
      have hle' : |x| ^ (n + 1) / (n + 1 : ℝ) ≤ |x| ^ (n + 1) := by
        have := (div_le_iff₀ hpos).2 hle
        simpa [mul_comm] using this
      have hnorm :
          ‖x ^ (n + 1) / (n + 1)‖ = |x| ^ (n + 1) / (n + 1 : ℝ) := by
        have hnonneg : 0 ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.zero_le (n + 1)
        simp [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      simpa [hnorm] using hle'
    have hsum_norm :
        Summable fun n : ℕ => ‖x ^ (n + 1) / (n + 1)‖ :=
      (Summable.of_norm_bounded (g := fun n : ℕ => |x| ^ (n + 1)) hgeom'
        (by
          intro n
          simpa using hbound n))
    have hsum := hsum_norm.of_norm
    have hsum_cond :
        Summable (L := SummationFilter.conditional ℕ)
          (fun n : ℕ => x ^ (n + 1) / (n + 1)) := by
      exact hsum.mono_filter h_cond_le_uncond
    have hsum_norm_cond :
        Summable (L := SummationFilter.conditional ℕ)
          (fun n : ℕ => ‖x ^ (n + 1) / (n + 1)‖) := by
      exact hsum_norm.mono_filter h_cond_le_uncond
    exact ⟨hsum_cond, hsum_norm_cond⟩
  · refine ⟨alternating_harmonic_conditional.1,
      alternating_harmonic_conditional.2, ?_, ?_⟩
    · -- divergence at `x = 1`
      intro hsum
      rcases hsum with ⟨l, hl⟩
      have hIic :
          Filter.Tendsto
            ((fun s : Finset ℕ =>
              ∑ i ∈ s, (1 : ℝ) / (i + 1)) ∘ Finset.Iic)
            Filter.atTop (𝓝 l) := by
        simpa only [HasSum, SummationFilter.conditional_filter_eq_map_Iic,
          Filter.tendsto_map'_iff, one_pow] using hl
      have hIic_range : ∀ n : ℕ, Finset.Iic n = Finset.range (n + 1) := by
        intro n; ext i; simp [Nat.lt_succ_iff]
      have hpartial :
          Filter.Tendsto
            (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), (1 : ℝ) / (i + 1))
            Filter.atTop (𝓝 l) := by
        have hIic' :
            Filter.Tendsto
              (fun n : ℕ =>
                ∑ i ∈ Finset.Iic n, (1 : ℝ) / (i + 1))
              Filter.atTop (𝓝 l) := by
          simpa [Function.comp] using! hIic
        simpa [hIic_range] using! hIic'
      have hdiv :
          Filter.Tendsto
            (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), (1 : ℝ) / (i + 1))
            Filter.atTop Filter.atTop :=
        Real.tendsto_sum_range_one_div_nat_succ_atTop.comp
          (by simpa using (Filter.tendsto_add_atTop_nat 1))
      have hsmall : ∀ᶠ n in Filter.atTop,
          ∑ i ∈ Finset.range (n + 1), (1 : ℝ) / (i + 1) < l + (1 : ℝ) / 2 := by
        have hmem :
            {y : ℝ | dist y l < 1 / 2} ∈ 𝓝 l := by
          have hpos : (0 : ℝ) < (1 : ℝ) / 2 := by norm_num
          simpa [Metric.ball, Real.dist_eq] using (Metric.ball_mem_nhds l hpos)
        have hnear := hpartial.eventually hmem
        refine hnear.mono ?_
        intro n hn
        have hdist : |∑ i ∈ Finset.range (n + 1), (1 : ℝ) / (i + 1) - l| < 1 / 2 := by
          simpa [Real.dist_eq] using hn
        have hupper : ∑ i ∈ Finset.range (n + 1), (1 : ℝ) / (i + 1) - l < 1 / 2 :=
          (abs_lt.mp hdist).2
        linarith
      have hlarge : ∀ᶠ n in Filter.atTop,
          l + (1 : ℝ) / 2 ≤ ∑ i ∈ Finset.range (n + 1), (1 : ℝ) / (i + 1) :=
        (Filter.tendsto_atTop.1 hdiv) (l + (1 : ℝ) / 2)
      have hcontr := hsmall.and hlarge
      rcases hcontr.exists with ⟨N, hN⟩
      exact (not_lt_of_ge hN.2) hN.1
    · -- divergence when `|x| > 1`
      intro hx_gt
      classical
      -- let `δ = |x| - 1 > 0`, so `|x| = 1 + δ`
      set δ : ℝ := |x| - 1 with hδdef
      have hδ_pos : 0 < δ := by linarith
      have h_abs : |x| = 1 + δ := by linarith
      -- Bernoulli inequality: `(1 + δ) ^ (n + 1) ≥ 1 + (n + 1) * δ`
      have hbernoulli :
          ∀ n : ℕ, (1 + δ) ^ (n + 1) ≥ 1 + (n + 1 : ℝ) * δ := by
        intro n
        have hge : (-2 : ℝ) ≤ δ := by linarith
        simpa using (one_add_mul_le_pow (a := δ) hge (n + 1))
      have hge_terms :
          ∀ n : ℕ, δ ≤ (1 + δ) ^ (n + 1) / (n + 1 : ℝ) := by
        intro n
        have hpos : 0 < (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
        have hbern := hbernoulli n
        have hbern_div :
            (1 + (n + 1 : ℝ) * δ) / (n + 1 : ℝ) ≤
              (1 + δ) ^ (n + 1) / (n + 1 : ℝ) := by
          have hnonneg : 0 ≤ (n + 1 : ℝ) := le_of_lt hpos
          exact div_le_div_of_nonneg_right hbern hnonneg
        have hsplit :
            (1 + (n + 1 : ℝ) * δ) / (n + 1 : ℝ) = δ + 1 / (n + 1 : ℝ) := by
          have hne : (n + 1 : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
          field_simp [hne]
          ring
        have hge : δ ≤ δ + 1 / (n + 1 : ℝ) := by
          have hpos_div : 0 ≤ 1 / (n + 1 : ℝ) := one_div_nonneg.mpr (le_of_lt hpos)
          linarith
        have hbern_div'' :
            δ + 1 / (n + 1 : ℝ) ≤ (1 + δ) ^ (n + 1) / (n + 1 : ℝ) := by
          simpa [hsplit] using hbern_div
        linarith
      -- the terms of the series are eventually bounded below by `δ`
      have hnorm_ge :
          ∀ n : ℕ, δ ≤ ‖x ^ (n + 1) / (n + 1 : ℝ)‖ := by
        intro n
        have hpos : 0 < (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
        have hpos' : 0 ≤ (n + 1 : ℝ) := le_of_lt hpos
        have hnorm :
            ‖x ^ (n + 1) / (n + 1 : ℝ)‖ =
              (1 + δ) ^ (n + 1) / (n + 1 : ℝ) := by
          have hden : ‖(n + 1 : ℝ)‖ = (n + 1 : ℝ) := by simpa using abs_of_nonneg hpos'
          calc
            ‖x ^ (n + 1) / (n + 1 : ℝ)‖
                = ‖x ^ (n + 1)‖ * ‖(n + 1 : ℝ)‖⁻¹ := by
                    simp [div_eq_mul_inv, norm_mul]
            _ = |x| ^ (n + 1) * (n + 1 : ℝ)⁻¹ := by
                    simp [Real.norm_eq_abs, hden]
            _ = |x| ^ (n + 1) / (n + 1 : ℝ) := by ring
            _ = (1 + δ) ^ (n + 1) / (n + 1 : ℝ) := by
                    simp [h_abs, div_eq_mul_inv]
        calc
          δ ≤ (1 + δ) ^ (n + 1) / (n + 1 : ℝ) := hge_terms n
          _ = ‖x ^ (n + 1) / (n + 1 : ℝ)‖ := by simp [hnorm]
      -- contradiction with vanishing terms of a summable series
      intro hsum
      rcases hsum with ⟨l, hl⟩
      let f : ℕ → ℝ := fun n => x ^ (n + 1) / (n + 1 : ℝ)
      have hIic :
          Filter.Tendsto
            ((fun s : Finset ℕ => ∑ i ∈ s, f i) ∘ Finset.Iic)
            Filter.atTop (𝓝 l) := by
        simpa only [HasSum, SummationFilter.conditional_filter_eq_map_Iic,
          Filter.tendsto_map'_iff, f] using hl
      have hIic_range : ∀ n : ℕ, Finset.Iic n = Finset.range (n + 1) := by
        intro n; ext i; simp [Nat.lt_succ_iff]
      have hpartial :
          Filter.Tendsto
            (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), f i)
            Filter.atTop (𝓝 l) := by
        have hIic' :
            Filter.Tendsto
              (fun n : ℕ => ∑ i ∈ Finset.Iic n, f i)
              Filter.atTop (𝓝 l) := by
          simpa [Function.comp] using! hIic
        simpa [hIic_range] using! hIic'
      have hpartial_succ :
          Filter.Tendsto
            (fun n : ℕ => ∑ i ∈ Finset.range (n + 2), f i)
            Filter.atTop (𝓝 l) :=
        hpartial.comp (by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
          (Filter.tendsto_add_atTop_nat 1))
      have hlim_shift :
          Filter.Tendsto (fun n : ℕ => f (n + 1)) Filter.atTop (𝓝 0) := by
        have hdiff :
            Filter.Tendsto
              (fun n : ℕ =>
                ∑ i ∈ Finset.range (n + 2), f i -
                  ∑ i ∈ Finset.range (n + 1), f i)
              Filter.atTop (𝓝 (l - l)) :=
          hpartial_succ.sub hpartial
        have hdiff' :
            (fun n : ℕ =>
                ∑ i ∈ Finset.range (n + 2), f i -
                  ∑ i ∈ Finset.range (n + 1), f i) =
              fun n : ℕ => f (n + 1) := by
          funext n
          simp [f, Finset.sum_range_succ, add_comm, add_left_comm, add_assoc,
            sub_eq_add_neg]
        have hzero : (l - l : ℝ) = 0 := by ring
        simpa [hdiff', hzero] using hdiff
      have hlim :
          Filter.Tendsto f Filter.atTop (𝓝 0) :=
        (Filter.tendsto_add_atTop_iff_nat 1).1 hlim_shift
      have hlim_abs :
          Filter.Tendsto (fun n : ℕ => ‖x ^ (n + 1) / (n + 1 : ℝ)‖)
            Filter.atTop (𝓝 0) := by
          simpa [f] using hlim.norm
      have hsmall :
          ∀ᶠ n : ℕ in Filter.atTop, ‖x ^ (n + 1) / (n + 1 : ℝ)‖ < δ := by
        have hmem :
            {y : ℝ | dist y 0 < δ} ∈ 𝓝 (0 : ℝ) := by
          have hpos : 0 < δ := hδ_pos
          simpa [Metric.ball, Real.dist_eq] using (Metric.ball_mem_nhds (0 : ℝ) hpos)
        have hpre := hlim_abs.eventually hmem
        refine hpre.mono ?_
        intro n hn
        simpa [Real.dist_eq] using hn
      have hlarge : ∀ᶠ n : ℕ in Filter.atTop, δ ≤ ‖x ^ (n + 1) / (n + 1 : ℝ)‖ :=
        Filter.Eventually.of_forall hnorm_ge
      rcases (Filter.eventually_atTop.1 (hlarge.and hsmall)) with ⟨N, hN⟩
      have hge := (hN N le_rfl).1
      have hlt := (hN N le_rfl).2
      exact (not_lt_of_ge hge) hlt

end Real
