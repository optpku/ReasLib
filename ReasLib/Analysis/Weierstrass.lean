/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.SpecialFunctions.Trigonometric
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# A continuous nowhere differentiable cosine series

The Weierstrass function here is the sum of cosines with coefficients
`4⁻⁽ⁿ⁺¹⁾` and frequencies `32ⁿ⁺¹ * π`. The geometric bound on the
coefficients gives uniform convergence of the partial sums and continuity.

Suitable quarter-turn shifts give unbounded difference quotients at every
point, ruling out differentiability. A separate mesh estimate gives, at
every point and every scale `m ≥ 1`, a secant within distance `32⁻ᵐ`
whose absolute slope is at least `8ᵐ / 2`.

## References

* Terence Tao, *Analysis II*, Sections 3.7 and 4.7.
-/

@[expose] public section

namespace Weierstrass

/-- The real cosine series with coefficients 4⁻⁽ⁿ⁺¹⁾ and frequencies 32ⁿ⁺¹π. -/
noncomputable def function (x : ℝ) : ℝ :=
  ∑' n : ℕ,
    ((4 : ℝ) ^ (n + 1))⁻¹ * Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * x)

/-- The function is the cosine series with coefficients 4⁻⁽ⁿ⁺¹⁾ and frequencies 32ⁿ⁺¹π. -/
theorem function_eq_tsum (x : ℝ) :
    function x = ∑' n : ℕ,
      ((4 : ℝ) ^ (n + 1))⁻¹ * Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * x) := rfl

/-- The summand with coefficient 4⁻⁽ⁿ⁺¹⁾ and cosine frequency 32ⁿ⁺¹π. -/
noncomputable def term (n : ℕ) (x : ℝ) : ℝ :=
  ((4 : ℝ) ^ (n + 1))⁻¹ * Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * x)

/-- The nth summand is its geometric coefficient times the corresponding cosine. -/
theorem term_eq (n : ℕ) (x : ℝ) :
    term n x = ((4 : ℝ) ^ (n + 1))⁻¹ *
      Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * x) := rfl

/-- Each summand of the cosine series is continuous. -/
lemma continuous_term (n : ℕ) :
    Continuous
      (fun x : ℝ =>
        ((4 : ℝ) ^ (n + 1))⁻¹ *
          Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * x)) := by
  have hlin :
      Continuous (fun x : ℝ => (((32 : ℝ) ^ (n + 1)) * Real.pi) * x) :=
    continuous_const.mul continuous_id
  have hcos :
      Continuous
        (fun x : ℝ => Real.cos ((((32 : ℝ) ^ (n + 1)) * Real.pi) * x)) :=
    Real.continuous_cos.comp hlin
  simpa [mul_assoc] using! (continuous_const.mul hcos)

/-- The inverse powers of four equal the corresponding powers of one quarter. -/
private lemma coeff_eq (n : ℕ) :
    ((4 : ℝ) ^ (n + 1))⁻¹ = (1 / 4 : ℝ) ^ (n + 1) := by
  calc
    ((4 : ℝ) ^ (n + 1))⁻¹ = ((4 : ℝ)⁻¹) ^ (n + 1) := by
      simpa using (inv_pow (4 : ℝ) (n + 1)).symm
    _ = (1 / 4 : ℝ) ^ (n + 1) := by norm_num [one_div]

/-- The geometric majorant with ratio one quarter is summable. -/
private lemma summable_majorant :
    Summable (fun n : ℕ => (1 / 4 : ℝ) ^ (n + 1)) := by
  have hgeom : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using hgeom.mul_left (1 / 4 : ℝ)

/-- The norm of each summand is bounded uniformly by its geometric coefficient. -/
lemma norm_term_le (n : ℕ) (x : ℝ) :
    ‖((4 : ℝ) ^ (n + 1))⁻¹ *
        Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * x)‖ ≤
      (1 / 4 : ℝ) ^ (n + 1) := by
  have hcos :
      ‖Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * x)‖ ≤ (1 : ℝ) := by
    simpa [Real.norm_eq_abs] using
      (Real.abs_cos_le_one (((32 : ℝ) ^ (n + 1)) * Real.pi * x))
  have hpow_nonneg : 0 ≤ (1 / 4 : ℝ) ^ (n + 1) := by positivity
  calc
    ‖((4 : ℝ) ^ (n + 1))⁻¹ * Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * x)‖
        = ‖(1 / 4 : ℝ) ^ (n + 1) * Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * x)‖ := by
            rw [coeff_eq]
    _ = ‖(1 / 4 : ℝ) ^ (n + 1)‖ * ‖Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * x)‖ :=
          by rw [norm_mul]
    _ ≤ ‖(1 / 4 : ℝ) ^ (n + 1)‖ * 1 :=
          mul_le_mul_of_nonneg_left hcos (norm_nonneg _)
    _ = (1 / 4 : ℝ) ^ (n + 1) := by
          simp [Real.norm_eq_abs, abs_of_nonneg hpow_nonneg]

/-- The Weierstrass cosine series defines a continuous real function. -/
theorem continuous : Continuous function :=
  by
    simpa [function] using!
      (continuous_tsum
        (fun n : ℕ => continuous_term n)
        summable_majorant
        (fun n x => norm_term_le n x))

/-- At each frequency and real point, an odd quarter-turn gives a cosine increment of absolute value at least one. -/
private lemma phase_choice (x : ℝ) (N : ℕ) :
    ∃ j ∈ ({1, 3} : Set ℕ),
      1 ≤
        |Real.cos ((((32 : ℝ) ^ (N + 1)) * Real.pi * x) + (j : ℝ) * Real.pi / 2) -
            Real.cos (((32 : ℝ) ^ (N + 1)) * Real.pi * x)| := by
  simpa using
    Real.exists_quarter_turn_cos_sub_ge_one (((32 : ℝ) ^ (N + 1)) * Real.pi * x)

/-- A chosen index in {1, 3} giving a cosine increment of absolute value at least one at the specified frequency. -/
noncomputable def phaseIndex (x : ℝ) (N : ℕ) : ℕ :=
  Classical.choose (show ∃ j ∈ ({1, 3} : Set ℕ),
    1 ≤ |Real.cos ((((32 : ℝ) ^ (N + 1)) * Real.pi * x) + (j : ℝ) * Real.pi / 2) -
      Real.cos (((32 : ℝ) ^ (N + 1)) * Real.pi * x)| from by
        exact phase_choice x N)

/-- The phase index is chosen from the odd quarter-turn cosine increment theorem. -/
theorem phaseIndex_eq (x : ℝ) (N : ℕ) :
    phaseIndex x N = Classical.choose
      (Real.exists_quarter_turn_cos_sub_ge_one (((32 : ℝ) ^ (N + 1)) * Real.pi * x)) := rfl

/-- The chosen phase index belongs to {1, 3}. -/
lemma phaseIndex_mem (x : ℝ) (N : ℕ) :
    phaseIndex x N ∈ ({1, 3} : Set ℕ) := by
  exact (Classical.choose_spec (phase_choice x N)).1

/-- The cosine increment determined by the chosen phase index has absolute value at least one. -/
lemma one_le_abs_cos_increment (x : ℝ) (N : ℕ) :
    1 ≤
      |Real.cos
            ((((32 : ℝ) ^ (N + 1)) * Real.pi * x) +
              (phaseIndex x N : ℝ) * Real.pi / 2) -
          Real.cos (((32 : ℝ) ^ (N + 1)) * Real.pi * x)| := by
  exact (Classical.choose_spec (phase_choice x N)).2

/-- The chosen phase index is strictly positive. -/
private lemma phaseIndex_pos (x : ℝ) (N : ℕ) :
    0 < (phaseIndex x N : ℝ) := by
  have hmem := phaseIndex_mem x N
  have hcases :
      phaseIndex x N = 1 ∨
        phaseIndex x N = 3 := by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
  rcases hcases with h1 | h3
  · norm_num [h1]
  · norm_num [h3]

/-- The positive increment obtained by dividing the chosen phase index by twice the frequency power. -/
noncomputable def scale (x : ℝ) (N : ℕ) : ℝ :=
  (phaseIndex x N : ℝ) / (2 * (32 : ℝ) ^ (N + 1))

/-- The chosen increment is the phase index divided by twice the frequency power. -/
theorem scale_eq (x : ℝ) (N : ℕ) :
    scale x N = (phaseIndex x N : ℝ) / (2 * (32 : ℝ) ^ (N + 1)) := rfl

/-- Every chosen increment is strictly positive. -/
lemma scale_pos (x : ℝ) (N : ℕ) :
    0 < scale x N := by
  unfold scale
  refine div_pos (phaseIndex_pos x N) ?_
  positivity

/-- The chosen phase index equals either one or three. -/
private lemma phaseIndex_eq_one_or_three (x : ℝ) (N : ℕ) :
    phaseIndex x N = 1 ∨
      phaseIndex x N = 3 := by
  have hmem := phaseIndex_mem x N
  simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem

/-- The chosen phase index is at most three. -/
private lemma phaseIndex_le_three (x : ℝ) (N : ℕ) :
    (phaseIndex x N : ℝ) ≤ 3 := by
  rcases phaseIndex_eq_one_or_three x N with h1 | h3
  · norm_num [h1]
  · norm_num [h3]

/-- Each chosen increment is at most 3/(2·32ⁿ⁺¹). -/
lemma scale_le (x : ℝ) (N : ℕ) :
    scale x N ≤ (3 : ℝ) / (2 * (32 : ℝ) ^ (N + 1)) := by
  unfold scale
  refine div_le_div_of_nonneg_right ?_ ?_
  · exact phaseIndex_le_three x N
  · positivity

/-- The sequence 3/(2·32ⁿ⁺¹) converges to zero. -/
private lemma tendsto_scale_bound :
    Filter.Tendsto (fun N : ℕ => (3 : ℝ) / (2 * (32 : ℝ) ^ (N + 1)))
      Filter.atTop (nhds (0 : ℝ)) := by
  have hpow0 :
      Filter.Tendsto (fun N : ℕ => (1 / 32 : ℝ) ^ N) Filter.atTop (nhds (0 : ℝ)) := by
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hpow1 :
      Filter.Tendsto (fun N : ℕ => (1 / 32 : ℝ) ^ (N + 1)) Filter.atTop (nhds (0 : ℝ)) := by
    simpa using! hpow0.comp (Filter.tendsto_add_atTop_nat 1)
  have hmul :
      Filter.Tendsto (fun N : ℕ => (3 / 2 : ℝ) * ((1 / 32 : ℝ) ^ (N + 1)))
        Filter.atTop (nhds ((3 / 2 : ℝ) * 0)) :=
    (tendsto_const_nhds.mul hpow1)
  have hEq :
      (fun N : ℕ => (3 : ℝ) / (2 * (32 : ℝ) ^ (N + 1))) =
        (fun N : ℕ => (3 / 2 : ℝ) * ((1 / 32 : ℝ) ^ (N + 1))) := by
    funext N
    have hpow_ne : (32 : ℝ) ^ (N + 1) ≠ 0 := by positivity
    calc
      (3 : ℝ) / (2 * (32 : ℝ) ^ (N + 1)) = (3 / 2 : ℝ) * ((32 : ℝ) ^ (N + 1))⁻¹ := by
        field_simp [div_eq_mul_inv, hpow_ne]
      _ = (3 / 2 : ℝ) * ((1 / 32 : ℝ) ^ (N + 1)) := by
        simp [one_div, inv_pow]
  rw [hEq]
  simpa using hmul

/-- At each real point, the chosen increments converge to zero. -/
lemma tendsto_scale (x : ℝ) :
    Filter.Tendsto (fun N : ℕ => scale x N)
      Filter.atTop (nhds (0 : ℝ)) := by
  have hconst0 : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_const_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hconst0
    tendsto_scale_bound ?_ ?_
  · exact fun N => le_of_lt (scale_pos x N)
  · exact fun N => scale_le x N

/-- At each real point, the chosen increments converge to zero through positive values. -/
private lemma tendsto_scale_right (x : ℝ) :
    Filter.Tendsto (fun N : ℕ => scale x N)
      Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
  refine tendsto_nhdsWithin_iff.2 ?_
  exact ⟨
    tendsto_scale x,
    Filter.Eventually.of_forall (fun N => scale_pos x N)
  ⟩

/-- A real sequence whose absolute value dominates 8ⁿ cannot converge to a finite real limit. -/
private lemma not_tendsto_of_pow_le_abs
    {q : ℕ → ℝ} (hbound : ∀ N : ℕ, (8 : ℝ) ^ N ≤ |q N|) (L : ℝ) :
    ¬ Filter.Tendsto q Filter.atTop (nhds L) := by
  intro hq
  have hball : ∀ᶠ N : ℕ in Filter.atTop, q N ∈ Metric.ball L 1 := by
    have hmem : Metric.ball L 1 ∈ nhds L := by
      exact Metric.ball_mem_nhds L (by norm_num)
    exact Filter.Tendsto.eventually hq hmem
  have hupper : ∀ᶠ N : ℕ in Filter.atTop, |q N| ≤ |L| + 1 := by
    filter_upwards [hball] with N hN
    have hdist : dist (q N) L < 1 := hN
    have hsub : |q N - L| < 1 := by
      simpa [Real.dist_eq] using hdist
    have hqle : |q N| ≤ |q N - L| + |L| := by
      have habs : |(q N - L) + L| ≤ |q N - L| + |L| := by
        simpa [Real.norm_eq_abs] using (norm_add_le (q N - L) L)
      simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using habs
    have hlt : |q N| < |L| + 1 := by
      linarith
    exact le_of_lt hlt
  have hpow :
      Filter.Tendsto (fun N : ℕ => (8 : ℝ) ^ N) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hlarge : ∀ᶠ N : ℕ in Filter.atTop, |L| + 2 ≤ (8 : ℝ) ^ N :=
    (Filter.tendsto_atTop.1 hpow) (|L| + 2)
  rcases Filter.eventually_atTop.1 hupper with ⟨N1, hN1⟩
  rcases Filter.eventually_atTop.1 hlarge with ⟨N2, hN2⟩
  let N : ℕ := max N1 N2
  have hpowLower : |L| + 2 ≤ (8 : ℝ) ^ N := hN2 N (le_max_right _ _)
  have hqUpper : |q N| ≤ |L| + 1 := hN1 N (le_max_left _ _)
  have hqLower : (8 : ℝ) ^ N ≤ |q N| := hbound N
  linarith

/-- At every real point, the sequence of summands is summable. -/
lemma summable_term (x : ℝ) :
    Summable (fun n : ℕ => term n x) := by
  have hsummable_norm :
      Summable (fun n : ℕ => ‖term n x‖) := by
    refine Summable.of_nonneg_of_le
      (f := fun n : ℕ => (1 / 4 : ℝ) ^ (n + 1))
      (g := fun n : ℕ => ‖term n x‖)
      (fun n => by positivity)
      ?_
      summable_majorant
    intro n
    simpa [term] using
      norm_term_le n x
  exact (summable_norm_iff.mp hsummable_norm)

/-- A chosen increment leaves every higher-frequency cosine unchanged. -/
lemma cos_shift_eq_of_lt
    (x : ℝ) (N n : ℕ) (hn : N < n) :
    Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * (x + scale x N)) =
      Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * x) := by
  rcases Nat.exists_eq_add_of_lt hn with ⟨k, hk⟩
  have hshift :
      ((32 : ℝ) ^ (n + 1)) * Real.pi * scale x N =
        ((phaseIndex x N * 8 * 32 ^ k : ℕ) : ℝ) *
          (2 * Real.pi) := by
    have hn1 : n + 1 = (N + 1) + (k + 1) := by omega
    have hpowN_ne : ((32 : ℝ) ^ (N + 1)) ≠ 0 := by positivity
    calc
      ((32 : ℝ) ^ (n + 1)) * Real.pi * scale x N
          = ((32 : ℝ) ^ ((N + 1) + (k + 1))) * Real.pi *
              scale x N := by simpa [hn1]
      _ = ((32 : ℝ) ^ (N + 1) * (32 : ℝ) ^ (k + 1)) * Real.pi *
            scale x N := by rw [pow_add]
      _ = (((phaseIndex x N : ℝ) * (32 : ℝ) ^ (k + 1)) *
            Real.pi / 2) := by
            unfold scale
            field_simp [hpowN_ne]
      _ = ((phaseIndex x N * 8 * 32 ^ k : ℕ) : ℝ) *
            (2 * Real.pi) := by
            calc
              (((phaseIndex x N : ℝ) * (32 : ℝ) ^ (k + 1)) *
                  Real.pi / 2)
                  = ((phaseIndex x N : ℝ) * 8 * ((32 : ℝ) ^ k)) *
                      (2 * Real.pi) := by
                        ring_nf
              _ = ((phaseIndex x N * 8 * 32 ^ k : ℕ) : ℝ) *
                    (2 * Real.pi) := by
                      norm_num [Nat.cast_mul, Nat.cast_pow, mul_assoc, mul_left_comm, mul_comm]
  calc
    Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * (x + scale x N))
        = Real.cos ((((32 : ℝ) ^ (n + 1)) * Real.pi * x) +
            (((32 : ℝ) ^ (n + 1)) * Real.pi * scale x N)) := by
            ring_nf
    _ = Real.cos ((((32 : ℝ) ^ (n + 1)) * Real.pi * x) +
          (((phaseIndex x N * 8 * 32 ^ k : ℕ) : ℝ) *
            (2 * Real.pi))) := by rw [hshift]
    _ = Real.cos (((32 : ℝ) ^ (n + 1)) * Real.pi * x) := by
          simpa [add_assoc] using
            Real.cos_add_nat_mul_two_pi
              ((((32 : ℝ) ^ (n + 1)) * Real.pi * x))
              (phaseIndex x N * 8 * 32 ^ k)

/-- The ratio of the corresponding powers of thirty-two and four is a power of eight. -/
private lemma pow_ratio (N : ℕ) :
    ((4 : ℝ) ^ (N + 1))⁻¹ * ((32 : ℝ) ^ (N + 1)) = (8 : ℝ) ^ (N + 1) := by
  calc
    ((4 : ℝ) ^ (N + 1))⁻¹ * ((32 : ℝ) ^ (N + 1))
        = ((32 : ℝ) ^ (N + 1)) / ((4 : ℝ) ^ (N + 1)) := by ring
    _ = ((32 : ℝ) / (4 : ℝ)) ^ (N + 1) := by
          simpa using (div_pow (32 : ℝ) 4 (N + 1)).symm
    _ = (8 : ℝ) ^ (N + 1) := by norm_num

/-- The absolute difference quotient of the nth summand at a positive increment is at most π·8ⁿ⁺¹. -/
lemma abs_term_differenceQuotient_le
    (n : ℕ) (x h : ℝ) (hh : 0 < h) :
    |((term n (x + h) - term n x) / h)| ≤
      Real.pi * (8 : ℝ) ^ (n + 1) := by
  let c : ℝ := ((32 : ℝ) ^ (n + 1)) * Real.pi
  have hterm_xh :
      term n (x + h) =
        ((4 : ℝ) ^ (n + 1))⁻¹ * Real.cos (c * (x + h)) := by
    simp [term, c, mul_assoc, mul_left_comm, mul_comm]
  have hterm_x :
      term n x =
        ((4 : ℝ) ^ (n + 1))⁻¹ * Real.cos (c * x) := by
    simp [term, c, mul_assoc, mul_left_comm, mul_comm]
  have hterm_diff :
      term n (x + h) - term n x =
        ((4 : ℝ) ^ (n + 1))⁻¹ * (Real.cos (c * (x + h)) - Real.cos (c * x)) := by
    rw [hterm_xh, hterm_x]
    ring
  have hc_nonneg : 0 ≤ c := by
    dsimp [c]
    positivity
  have hcoeff_nonneg : 0 ≤ ((4 : ℝ) ^ (n + 1))⁻¹ := by positivity
  have hcos : |Real.cos (c * (x + h)) - Real.cos (c * x)| ≤ |c * (x + h) - c * x| :=
    Real.abs_cos_sub_cos_le (c * (x + h)) (c * x)
  calc
    |((term n (x + h) - term n x) / h)|
        = |(((4 : ℝ) ^ (n + 1))⁻¹ * (Real.cos (c * (x + h)) - Real.cos (c * x))) / h| := by
            rw [hterm_diff]
    _ =
        |((4 : ℝ) ^ (n + 1))⁻¹ * (Real.cos (c * (x + h)) - Real.cos (c * x))| / |h| := by
          rw [abs_div]
    _ = (((4 : ℝ) ^ (n + 1))⁻¹ * |Real.cos (c * (x + h)) - Real.cos (c * x)|) / h := by
          rw [abs_mul, abs_of_nonneg hcoeff_nonneg, abs_of_pos hh]
    _ ≤ (((4 : ℝ) ^ (n + 1))⁻¹ * |c * (x + h) - c * x|) / h := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcos hcoeff_nonneg)
            (le_of_lt hh)
    _ = (((4 : ℝ) ^ (n + 1))⁻¹ * (c * h)) / h := by
          congr 1
          have hlin : c * (x + h) - c * x = c * h := by ring
          rw [hlin, abs_of_nonneg (mul_nonneg hc_nonneg (le_of_lt hh))]
    _ = ((4 : ℝ) ^ (n + 1))⁻¹ * c := by field_simp [hh.ne']
    _ = Real.pi * (8 : ℝ) ^ (n + 1) := by
          dsimp [c]
          calc
            ((4 : ℝ) ^ (n + 1))⁻¹ * (((32 : ℝ) ^ (n + 1)) * Real.pi)
                = (((4 : ℝ) ^ (n + 1))⁻¹ * ((32 : ℝ) ^ (n + 1))) * Real.pi := by ring
            _ = ((8 : ℝ) ^ (n + 1)) * Real.pi := by
                  rw [pow_ratio n]
            _ = Real.pi * (8 : ℝ) ^ (n + 1) := by ring

/-- The sum of the first N positive powers of eight is at most (8/7)·8ᴺ. -/
private lemma sum_pow_le (N : ℕ) :
    (∑ n ∈ Finset.range N, (8 : ℝ) ^ (n + 1)) ≤ (8 / 7 : ℝ) * (8 : ℝ) ^ N := by
  have hsum :
      (∑ n ∈ Finset.range N, (8 : ℝ) ^ (n + 1))
        = (8 : ℝ) * (∑ n ∈ Finset.range N, (8 : ℝ) ^ n) := by
    calc
      (∑ n ∈ Finset.range N, (8 : ℝ) ^ (n + 1))
          = (∑ n ∈ Finset.range N, (8 : ℝ) ^ n * 8) := by
              refine Finset.sum_congr rfl ?_
              intro n hn
              simp [pow_succ, mul_comm]
      _ = (∑ n ∈ Finset.range N, 8 * (8 : ℝ) ^ n) := by
            refine Finset.sum_congr rfl ?_
            intro n hn
            ring
      _ = (8 : ℝ) * (∑ n ∈ Finset.range N, (8 : ℝ) ^ n) := by
            simp [Finset.mul_sum]
  have hgeom :
      (∑ n ∈ Finset.range N, (8 : ℝ) ^ n) = (((8 : ℝ) ^ N) - 1) / 7 := by
    calc
      (∑ n ∈ Finset.range N, (8 : ℝ) ^ n) = (((8 : ℝ) ^ N) - 1) / ((8 : ℝ) - 1) := by
        simpa using (geom_sum_eq (x := (8 : ℝ)) (by norm_num : (8 : ℝ) ≠ 1) N)
      _ = (((8 : ℝ) ^ N) - 1) / 7 := by norm_num
  have hdiv : ((((8 : ℝ) ^ N) - 1) / 7) ≤ (((8 : ℝ) ^ N) / 7) := by
    have hsub : ((8 : ℝ) ^ N) - 1 ≤ (8 : ℝ) ^ N := by linarith
    exact div_le_div_of_nonneg_right hsub (by norm_num)
  calc
    (∑ n ∈ Finset.range N, (8 : ℝ) ^ (n + 1))
        = (8 : ℝ) * ((((8 : ℝ) ^ N) - 1) / 7) := by rw [hsum, hgeom]
    _ ≤ (8 : ℝ) * (((8 : ℝ) ^ N) / 7) := by
          exact mul_le_mul_of_nonneg_left hdiv (by norm_num)
    _ = (8 / 7 : ℝ) * (8 : ℝ) ^ N := by ring

/-- Dividing the nth coefficient by j/(2·32ⁿ⁺¹) yields (16/j)·8ⁿ for positive j. -/
private lemma coeff_div_scale (N j : ℕ) (hjpos : 0 < (j : ℝ)) :
    ((4 : ℝ) ^ (N + 1))⁻¹ / ((j : ℝ) / (2 * (32 : ℝ) ^ (N + 1))) =
      ((16 : ℝ) / j) * (8 : ℝ) ^ N := by
  have hpow4_ne : ((4 : ℝ) ^ (N + 1)) ≠ 0 := by positivity
  have hpow32_ne : ((32 : ℝ) ^ (N + 1)) ≠ 0 := by positivity
  have hj_ne : (j : ℝ) ≠ 0 := ne_of_gt hjpos
  have hpow32 : (32 : ℝ) ^ N = (4 : ℝ) ^ N * (8 : ℝ) ^ N := by
    calc
      (32 : ℝ) ^ N = ((4 : ℝ) * (8 : ℝ)) ^ N := by norm_num
      _ = (4 : ℝ) ^ N * (8 : ℝ) ^ N := by rw [mul_pow]
  field_simp [hpow4_ne, hpow32_ne, hj_ne]
  rw [pow_succ, pow_succ, hpow32]
  ring

/-- At a chosen increment, the difference quotient splits into the matching-frequency term and the lower-frequency sum. -/
private lemma differenceQuotient_split (x : ℝ) (N : ℕ) :
    let h := scale x N
    ((function (x + h) - function x) / h)
      =
      (((term N (x + h) - term N x) / h)
        +
        ∑ n ∈ Finset.range N,
          ((term n (x + h) - term n x) / h)) := by
  let h := scale x N
  have hs1 : Summable (fun n : ℕ => term n (x + h)) :=
    summable_term (x + h)
  have hs2 : Summable (fun n : ℕ => term n x) :=
    summable_term x
  have hscale_ne : h ≠ 0 := by
    exact ne_of_gt (by simpa [h] using scale_pos x N)
  have htsub :
      (∑' n : ℕ,
          (term n (x + h) - term n x))
        =
        (∑' n : ℕ, term n (x + h))
          -
          (∑' n : ℕ, term n x) := by
    simpa using (Summable.tsum_sub hs1 hs2)
  have hmul :
      (∑' n : ℕ,
          ((term n (x + h) - term n x) / h))
        =
        ((∑' n : ℕ,
            (term n (x + h) - term n x)) / h) :=
      by
        have hsdiff :
            Summable
              (fun n : ℕ =>
                term n (x + h) -
                  term n x) :=
          hs1.sub hs2
        have hpoint :
            (fun n : ℕ =>
              (term n (x + h) -
                  term n x) / h)
              =
              (fun n : ℕ =>
                h⁻¹ *
                  (term n (x + h) -
                    term n x)) := by
              funext n
              simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
        rw [hpoint]
        calc
          (∑' n : ℕ,
              h⁻¹ *
                (term n (x + h) -
                  term n x))
              = h⁻¹ *
                  (∑' n : ℕ,
                    (term n (x + h) -
                      term n x)) := by
                    simpa using (Summable.tsum_mul_left h⁻¹ hsdiff)
          _ =
              ((∑' n : ℕ,
                  (term n (x + h) -
                    term n x)) / h) := by
                simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  have htail_zero :
      ∀ m : ℕ,
        ((term (m + (N + 1)) (x + h) -
            term (m + (N + 1)) x) / h) = 0 := by
    intro m
    have hn : N < m + (N + 1) := by omega
    have hcosEq :
        Real.cos (((32 : ℝ) ^ ((m + (N + 1)) + 1)) * Real.pi * (x + h))
          =
          Real.cos (((32 : ℝ) ^ ((m + (N + 1)) + 1)) * Real.pi * x) := by
      simpa [h] using
        cos_shift_eq_of_lt x N (m + (N + 1)) hn
    simp [term, hcosEq]
  have hsplit :
      (∑' n : ℕ,
          ((term n (x + h) - term n x) / h))
        =
        (∑ n ∈ Finset.range (N + 1),
          ((term n (x + h) - term n x) / h)) :=
      by
        refine (tsum_eq_sum (s := Finset.range (N + 1)) ?_)
        intro n hn
        have hle : N + 1 ≤ n := by
          exact Nat.not_lt.mp (by simpa [Finset.mem_range] using hn)
        have hEq := htail_zero (n - (N + 1))
        have hindex : n - (N + 1) + (N + 1) = n := Nat.sub_add_cancel hle
        simpa [hindex, add_comm, add_left_comm, add_assoc] using hEq
  have hsplit2 :
      (∑ n ∈ Finset.range (N + 1),
        ((term n (x + h) - term n x) / h))
        =
        (((term N (x + h) - term N x) / h)
          +
          ∑ n ∈ Finset.range N,
            ((term n (x + h) - term n x) /
              h)) := by
    simpa [Finset.sum_range_succ, add_comm, add_left_comm, add_assoc]
  calc
    ((function (x + h) - function x) / h)
        =
        (((∑' n : ℕ, term n (x + h)) -
            (∑' n : ℕ, term n x)) / h) := by
              simp [function, term]
    _ =
        (∑' n : ℕ,
          ((term n (x + h) - term n x) / h)) :=
          by rw [hmul, htsub]
    _ =
        (∑ n ∈ Finset.range (N + 1),
          ((term n (x + h) - term n x) / h)) :=
          hsplit
    _ =
        (((term N (x + h) - term N x) / h)
          +
          ∑ n ∈ Finset.range N,
            ((term n (x + h) - term n x) / h)) :=
          hsplit2

/-- The matching-frequency difference quotient at a chosen increment has absolute value at least (16/3)·8ᴺ. -/
private lemma dominant_term_lower_bound (x : ℝ) (N : ℕ) :
    let h := scale x N
    ((16 / 3 : ℝ) * (8 : ℝ) ^ N) ≤
      |((term N (x + h) - term N x) / h)| := by
  let j : ℕ := phaseIndex x N
  let h : ℝ := scale x N
  let delta : ℝ :=
    Real.cos ((((32 : ℝ) ^ (N + 1)) * Real.pi * x) + (j : ℝ) * Real.pi / 2) -
      Real.cos (((32 : ℝ) ^ (N + 1)) * Real.pi * x)
  have hj_cases : j = 1 ∨ j = 3 := by
    simpa [j] using phaseIndex_eq_one_or_three x N
  have hj_pos : 0 < (j : ℝ) := by
    simpa [j] using phaseIndex_pos x N
  have hinc : 1 ≤ |delta| := by
    simpa [delta, j] using one_le_abs_cos_increment x N
  have harg : ((32 : ℝ) ^ (N + 1)) * Real.pi * h = (j : ℝ) * Real.pi / 2 := by
    dsimp [h, j, scale]
    have hpow_ne : ((32 : ℝ) ^ (N + 1)) ≠ 0 := by positivity
    field_simp [hpow_ne]
  have hcos_rewrite :
      Real.cos (((32 : ℝ) ^ (N + 1)) * Real.pi * (x + h)) -
          Real.cos (((32 : ℝ) ^ (N + 1)) * Real.pi * x) =
        delta := by
    have hlin :
        ((32 : ℝ) ^ (N + 1)) * Real.pi * (x + h)
          = (((32 : ℝ) ^ (N + 1)) * Real.pi * x) +
              (((32 : ℝ) ^ (N + 1)) * Real.pi * h) := by
      ring
    dsimp [delta]
    rw [hlin, harg]
  have hcoef : ((4 : ℝ) ^ (N + 1))⁻¹ / h = ((16 : ℝ) / j) * (8 : ℝ) ^ N := by
    dsimp [h, j]
    exact coeff_div_scale N (phaseIndex x N)
      (phaseIndex_pos x N)
  have hterm_rewrite :
      ((term N (x + h) - term N x) / h)
        = (((16 : ℝ) / j) * (8 : ℝ) ^ N) * delta := by
    have hterm_xh :
        term N (x + h)
          = ((4 : ℝ) ^ (N + 1))⁻¹ *
              Real.cos (((32 : ℝ) ^ (N + 1)) * Real.pi * (x + h)) := by
      simp [term]
    have hterm_x :
        term N x
          = ((4 : ℝ) ^ (N + 1))⁻¹ *
              Real.cos (((32 : ℝ) ^ (N + 1)) * Real.pi * x) := by
      simp [term]
    calc
      ((term N (x + h) - term N x) / h)
          = ((((4 : ℝ) ^ (N + 1))⁻¹ *
              (Real.cos (((32 : ℝ) ^ (N + 1)) * Real.pi * (x + h)) -
                Real.cos (((32 : ℝ) ^ (N + 1)) * Real.pi * x))) / h) := by
                rw [hterm_xh, hterm_x]
                ring
      _ = ((((4 : ℝ) ^ (N + 1))⁻¹ * delta) / h) := by rw [hcos_rewrite]
      _ = (((4 : ℝ) ^ (N + 1))⁻¹ / h) * delta := by ring
      _ = (((16 : ℝ) / j) * (8 : ℝ) ^ N) * delta := by rw [hcoef]
  have hcoef_ge : (16 / 3 : ℝ) ≤ (16 : ℝ) / j := by
    rcases hj_cases with h1 | h3
    · norm_num [h1]
    · norm_num [h3]
  have hcoef_nonneg : 0 ≤ (16 : ℝ) / j := by
    rcases hj_cases with h1 | h3
    · norm_num [h1]
    · norm_num [h3]
  have hpow_nonneg : 0 ≤ (8 : ℝ) ^ N := by positivity
  have hmain : ((16 / 3 : ℝ) * (8 : ℝ) ^ N) ≤ ((16 : ℝ) / j) * (8 : ℝ) ^ N := by
    exact mul_le_mul_of_nonneg_right hcoef_ge hpow_nonneg
  have hprod :
      ((16 / 3 : ℝ) * (8 : ℝ) ^ N) * 1 ≤ (((16 : ℝ) / j) * (8 : ℝ) ^ N) * |delta| := by
    exact mul_le_mul hmain hinc (by norm_num) (mul_nonneg hcoef_nonneg hpow_nonneg)
  have hcoef_abs :
      |(((16 : ℝ) / j) * (8 : ℝ) ^ N * delta)| = (((16 : ℝ) / j) * (8 : ℝ) ^ N) * |delta| := by
    calc
      |(((16 : ℝ) / j) * (8 : ℝ) ^ N * delta)|
          = |((16 : ℝ) / j) * (8 : ℝ) ^ N| * |delta| := by rw [abs_mul]
      _ = (((16 : ℝ) / j) * (8 : ℝ) ^ N) * |delta| := by
            rw [abs_of_nonneg (mul_nonneg hcoef_nonneg hpow_nonneg)]
  calc
    ((16 / 3 : ℝ) * (8 : ℝ) ^ N)
        = ((16 / 3 : ℝ) * (8 : ℝ) ^ N) * 1 := by ring
    _ ≤ (((16 : ℝ) / j) * (8 : ℝ) ^ N) * |delta| := hprod
    _ = |(((16 : ℝ) / j) * (8 : ℝ) ^ N * delta)| := by
          exact hcoef_abs.symm
    _ = |((term N (x + h) - term N x) / h)| := by
          rw [hterm_rewrite]

/-- The lower-frequency difference quotient sum at a chosen increment has absolute value at most (8π/7)·8ᴺ. -/
private lemma remainder_bound (x : ℝ) (N : ℕ) :
    let h := scale x N
    |∑ n ∈ Finset.range N,
        ((term n (x + h) - term n x) / h)|
      ≤ (8 * Real.pi / 7 : ℝ) * (8 : ℝ) ^ N := by
  let h : ℝ := scale x N
  have hpos : 0 < h := by simpa [h] using scale_pos x N
  have hsum_bound :
      (∑ n ∈ Finset.range N,
        |((term n (x + h) - term n x) / h)|)
        ≤
        (∑ n ∈ Finset.range N, Real.pi * (8 : ℝ) ^ (n + 1)) := by
    refine Finset.sum_le_sum ?_
    intro n hn
    exact abs_term_differenceQuotient_le n x h hpos
  have hgeom :
      (∑ n ∈ Finset.range N, (8 : ℝ) ^ (n + 1)) ≤ (8 / 7 : ℝ) * (8 : ℝ) ^ N :=
    sum_pow_le N
  have hpi_nonneg : 0 ≤ Real.pi := by positivity
  calc
    |∑ n ∈ Finset.range N,
        ((term n (x + h) - term n x) / h)|
        ≤
        ∑ n ∈ Finset.range N,
          |((term n (x + h) - term n x) / h)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∑ n ∈ Finset.range N, Real.pi * (8 : ℝ) ^ (n + 1)) := hsum_bound
    _ = Real.pi * (∑ n ∈ Finset.range N, (8 : ℝ) ^ (n + 1)) := by
          simp [Finset.mul_sum]
    _ ≤ Real.pi * ((8 / 7 : ℝ) * (8 : ℝ) ^ N) :=
          mul_le_mul_of_nonneg_left hgeom hpi_nonneg
    _ = (8 * Real.pi / 7 : ℝ) * (8 : ℝ) ^ N := by ring

/-- At each chosen increment, the absolute difference quotient of the series is at least 8ᴺ. -/
lemma pow_le_abs_differenceQuotient (x : ℝ) :
    ∀ N : ℕ,
      (8 : ℝ) ^ N ≤
        |(function (x + scale x N) -
            function x) /
          scale x N| := by
  intro N
  let h : ℝ := scale x N
  let dominant : ℝ :=
    ((term N (x + h) - term N x) / h)
  let remainder : ℝ :=
    ∑ n ∈ Finset.range N,
      ((term n (x + h) - term n x) / h)
  let dq : ℝ :=
    (function (x + h) - function x) / h
  have hsplit : dq = dominant + remainder := by
    simpa [h, dominant, remainder, dq] using
      differenceQuotient_split x N
  have hdominant : ((16 / 3 : ℝ) * (8 : ℝ) ^ N) ≤ |dominant| := by
    simpa [h, dominant] using dominant_term_lower_bound x N
  have hrem : |remainder| ≤ (8 * Real.pi / 7 : ℝ) * (8 : ℝ) ^ N := by
    simpa [h, remainder] using remainder_bound x N
  have hreverse : |dominant| - |remainder| ≤ |dq| := by
    have hdom_le : |dominant| ≤ |dq| + |remainder| := by
      have hdom_eq : dominant = dq - remainder := by linarith [hsplit]
      calc
        |dominant| = |dq - remainder| := by rw [hdom_eq]
        _ ≤ |dq| + |remainder| := abs_sub dq remainder
    linarith
  have hdom_minus_bound :
      ((16 / 3 : ℝ) * (8 : ℝ) ^ N) - ((8 * Real.pi / 7 : ℝ) * (8 : ℝ) ^ N) ≤ |dq| := by
    linarith [hdominant, hrem, hreverse]
  have hconst : (1 : ℝ) ≤ (16 / 3 : ℝ) - (8 * Real.pi / 7 : ℝ) := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith
  have hpow_nonneg : 0 ≤ (8 : ℝ) ^ N := by positivity
  have hscaled :
      (8 : ℝ) ^ N ≤
        ((16 / 3 : ℝ) * (8 : ℝ) ^ N) - ((8 * Real.pi / 7 : ℝ) * (8 : ℝ) ^ N) := by
    have hm :
        (1 : ℝ) * (8 : ℝ) ^ N ≤ ((16 / 3 : ℝ) - (8 * Real.pi / 7 : ℝ)) * (8 : ℝ) ^ N :=
      mul_le_mul_of_nonneg_right hconst hpow_nonneg
    have hm' :
        (8 : ℝ) ^ N ≤ ((16 / 3 : ℝ) - (8 * Real.pi / 7 : ℝ)) * (8 : ℝ) ^ N := by
      simpa using hm
    calc
      (8 : ℝ) ^ N ≤ ((16 / 3 : ℝ) - (8 * Real.pi / 7 : ℝ)) * (8 : ℝ) ^ N := hm'
      _ = ((16 / 3 : ℝ) * (8 : ℝ) ^ N) - ((8 * Real.pi / 7 : ℝ) * (8 : ℝ) ^ N) := by ring
  have htarget : (8 : ℝ) ^ N ≤ |dq| := le_trans hscaled hdom_minus_bound
  simpa [dq, h] using htarget

/-- The difference quotients along the chosen increments do not converge to any finite real limit. -/
private lemma not_tendsto_differenceQuotient (x L : ℝ) :
    ¬ Filter.Tendsto
      (fun N : ℕ =>
        (function (x + scale x N) -
            function x) /
          scale x N)
      Filter.atTop (nhds L) := by
  exact not_tendsto_of_pow_le_abs
    (q :=
      fun N : ℕ =>
        (function (x + scale x N) -
            function x) /
          scale x N)
    (pow_le_abs_differenceQuotient x)
    L

/-- Differentiability at a point implies convergence of the difference quotients along its chosen increments. -/
private lemma tendsto_differenceQuotient_of_differentiableAt
    (x : ℝ) (hx : DifferentiableAt ℝ function x) :
    ∃ L : ℝ,
      Filter.Tendsto
        (fun N : ℕ =>
          (function (x + scale x N) -
              function x) /
            scale x N)
        Filter.atTop (nhds L) := by
  refine ⟨deriv function x, ?_⟩
  have hslope :
      Filter.Tendsto
        (fun h : ℝ => h⁻¹ • (function (x + h) - function x))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv function x)) :=
    hx.hasDerivAt.tendsto_slope_zero_right
  have hslope' :
      Filter.Tendsto
        (fun h : ℝ => (function (x + h) - function x) / h)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv function x)) := by
    simpa [smul_eq_mul, div_eq_mul_inv, one_div, mul_assoc, mul_left_comm, mul_comm] using hslope
  exact hslope'.comp (tendsto_scale_right x)

/-- The Weierstrass cosine series is differentiable at no real point. -/
theorem not_differentiableAt :
    ∀ x : ℝ, ¬ DifferentiableAt ℝ function x :=
  by
    intro x hx
    rcases tendsto_differenceQuotient_of_differentiableAt x hx with
      ⟨L, hL⟩
    exact not_tendsto_differenceQuotient x L hL

/-- The range partial sums of the cosine series converge uniformly to its sum. -/
lemma tendstoUniformly_partialSums :
    TendstoUniformly (fun N x => ∑ n ∈ Finset.range N, term n x) function Filter.atTop := by
  change TendstoUniformly (fun N x => ∑ n ∈ Finset.range N, term n x)
    (fun x => ∑' n, term n x) Filter.atTop
  exact tendstoUniformly_tsum_nat summable_majorant (fun n x => norm_term_le n x)

/-- Each finite range partial sum of the cosine series is continuous on the real line. -/
private lemma continuous_partialSums (N : ℕ) :
    Continuous (fun x : ℝ => ∑ n ∈ Finset.range N, term n x) :=
  continuous_finsetSum (Finset.range N) (fun n _ => continuous_term n)

/-- The cosine series with coefficients 4⁻⁽ⁿ⁺¹⁾ and frequencies 32ⁿ⁺¹π converges uniformly
on the real line, and its sum is continuous. -/
theorem tendstoUniformly_partialSums_and_continuous :
    TendstoUniformly (fun N x => ∑ n ∈ Finset.range N, term n x) function Filter.atTop ∧
      Continuous function :=
  ⟨tendstoUniformly_partialSums, continuous⟩

/-- The increment of the nth summand across consecutive points of the 32⁻ᵐ mesh. -/
noncomputable def meshIncrementTerm (j : ℤ) (m n : ℕ) : ℝ :=
  term n (((j + 1 : ℤ) : ℝ) / (32 : ℝ) ^ m) - term n ((j : ℝ) / (32 : ℝ) ^ m)

/-- A mesh increment term is the difference of the summand at the two mesh endpoints. -/
theorem meshIncrementTerm_eq (j : ℤ) (m n : ℕ) :
    meshIncrementTerm j m n =
      term n (((j + 1 : ℤ) : ℝ) / (32 : ℝ) ^ m) -
        term n ((j : ℝ) / (32 : ℝ) ^ m) := rfl

/-- For n ≥ m, the phase shift 32^(n+1-m)π is a natural multiple of 2π. -/
private lemma mesh_phaseShift_eq_nat_mul_two_pi
    (m n : ℕ) (hmn : m ≤ n) :
    ∃ k : ℕ,
      ((32 : ℝ) ^ (n + 1 - m)) * Real.pi = (k : ℝ) * (2 * Real.pi) := by
  refine ⟨16 * 32 ^ (n - m), ?_⟩
  have hsub : n + 1 - m = (n - m) + 1 := by
    omega
  calc
    ((32 : ℝ) ^ (n + 1 - m)) * Real.pi
        = ((32 : ℝ) ^ ((n - m) + 1)) * Real.pi := by rw [hsub]
    _ = ((32 : ℝ) * (32 : ℝ) ^ (n - m)) * Real.pi := by rw [pow_succ']
    _ = ((16 : ℝ) * (32 : ℝ) ^ (n - m)) * (2 * Real.pi) := by ring
    _ = (((16 * 32 ^ (n - m) : ℕ) : ℝ) * (2 * Real.pi)) := by
          norm_num [Nat.cast_mul, Nat.cast_pow, mul_assoc, mul_left_comm, mul_comm]

/-- Every mode with index at least m vanishes across consecutive points of the 32⁻ᵐ mesh. -/
lemma meshIncrementTerm_eq_zero_of_le
    (j : ℤ) (m n : ℕ) (hnm : m ≤ n) :
    meshIncrementTerm j m n = 0 := by
  have hd_ne : ((32 : ℝ) ^ m) ≠ 0 := by positivity
  have hpow : ((32 : ℝ) ^ (n + 1)) = ((32 : ℝ) ^ m) * ((32 : ℝ) ^ (n + 1 - m)) := by
    have hsplit : n + 1 = m + (n + 1 - m) := by
      omega
    have hpow' := congrArg (fun t : ℕ => ((32 : ℝ) ^ t)) hsplit
    simpa [pow_add, mul_comm, mul_left_comm, mul_assoc] using hpow'
  rcases mesh_phaseShift_eq_nat_mul_two_pi m n hnm with ⟨k, hk⟩
  let d : ℝ := ((32 : ℝ) ^ m)
  let c : ℝ := ((32 : ℝ) ^ (n + 1)) * Real.pi
  let a1 : ℝ := c * (((j + 1 : ℤ) : ℝ) / d)
  let a0 : ℝ := c * ((j : ℝ) / d)
  have hfrac : (((j + 1 : ℤ) : ℝ) / d) = (j : ℝ) / d + 1 / d := by
    dsimp [d]
    field_simp [hd_ne]
    norm_num
  have hc_div : c * (1 / d) = ((32 : ℝ) ^ (n + 1 - m)) * Real.pi := by
    dsimp [c, d]
    rw [hpow]
    field_simp [hd_ne]
  have ha1 : a1 = a0 + ((32 : ℝ) ^ (n + 1 - m)) * Real.pi := by
    dsimp [a1, a0]
    rw [hfrac, mul_add, hc_div]
  have hcos : Real.cos a1 = Real.cos a0 := by
    rw [ha1, hk]
    simpa [add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] using
      (Real.cos_add_nat_mul_two_pi a0 k)
  unfold meshIncrementTerm term
  simp only [← one_div]
  dsimp [a1, a0, c, d] at hcos
  rw [hcos]
  ring

/-- The function increment across consecutive mesh points is the sum of the modes below m. -/
lemma function_sub_eq_sum_meshIncrementTerm
    (j : ℤ) (m : ℕ) :
    function (((j + 1 : ℤ) : ℝ) / ((32 : ℝ) ^ m)) -
        function ((j : ℝ) / ((32 : ℝ) ^ m)) =
      ∑ n ∈ Finset.range m, meshIncrementTerm j m n := by
  rw [show function (((j + 1 : ℤ) : ℝ) / (32 : ℝ) ^ m) -
      function ((j : ℝ) / (32 : ℝ) ^ m) = ∑' n, meshIncrementTerm j m n from
    ((summable_term _).tsum_sub (summable_term _)).symm]
  exact tsum_eq_sum (fun n hn => meshIncrementTerm_eq_zero_of_le j m n
    (by simpa [Finset.mem_range] using hn))

/-- The matching mesh mode has absolute increment 2/4ᵐ. -/
lemma abs_meshIncrementTerm_main
    (j : ℤ) (m : ℕ) (hm : 1 ≤ m) :
    |meshIncrementTerm j m (m - 1)| = 2 / (4 : ℝ) ^ m := by
  have h32m_ne : ((32 : ℝ) ^ m) ≠ 0 := by positivity
  have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have harg1 :
      ((32 : ℝ) ^ m) * Real.pi * (((j + 1 : ℤ) : ℝ) / ((32 : ℝ) ^ m)) =
        (((j + 1 : ℤ) : ℝ) * Real.pi) := by
    field_simp [h32m_ne]
  have harg0 :
      ((32 : ℝ) ^ m) * Real.pi * ((j : ℝ) / ((32 : ℝ) ^ m)) =
        (j : ℝ) * Real.pi := by
    field_simp [h32m_ne]
  unfold meshIncrementTerm term
  simp only [← one_div]
  rw [hm_sub, harg1, harg0]
  have hcos_shift :
      Real.cos ((((j + 1 : ℤ) : ℝ) * Real.pi)) = -Real.cos ((j : ℝ) * Real.pi) := by
    have hcast : (((j + 1 : ℤ) : ℝ) * Real.pi) = (j : ℝ) * Real.pi + Real.pi := by
      calc
        (((j + 1 : ℤ) : ℝ) * Real.pi) = (((j : ℤ) : ℝ) + 1) * Real.pi := by norm_num
        _ = (j : ℝ) * Real.pi + Real.pi := by ring
    rw [hcast, Real.cos_add_pi]
  rw [hcos_shift]
  have habsInt : |Real.cos ((j : ℝ) * Real.pi)| = 1 := by
    simpa [mul_comm] using (Real.abs_cos_int_mul_pi j)
  calc
    |(1 / (4 : ℝ) ^ m) * (-Real.cos ((j : ℝ) * Real.pi)) -
        (1 / (4 : ℝ) ^ m) * Real.cos ((j : ℝ) * Real.pi)|
        = |(1 / (4 : ℝ) ^ m) * (-2 * Real.cos ((j : ℝ) * Real.pi))| := by ring_nf
    _ = |1 / (4 : ℝ) ^ m| * |-2 * Real.cos ((j : ℝ) * Real.pi)| := by rw [abs_mul]
    _ = (1 / (4 : ℝ) ^ m) * (|(-2 : ℝ)| * |Real.cos ((j : ℝ) * Real.pi)|) := by
          rw [abs_of_nonneg (by positivity), abs_mul]
    _ = (1 / (4 : ℝ) ^ m) * 2 := by
          rw [habsInt]
          norm_num
    _ = 2 / (4 : ℝ) ^ m := by ring

/-- The sum of 8^(n+1) over n < m−1 is at most 8ᵐ/7 when m ≥ 1. -/
private lemma mesh_sum_pow_eight_le
    (m : ℕ) (hm : 1 ≤ m) :
    (∑ n ∈ Finset.range (m - 1), (8 : ℝ) ^ (n + 1)) ≤ ((8 : ℝ) ^ m) / 7 := by
  calc
    (∑ n ∈ Finset.range (m - 1), (8 : ℝ) ^ (n + 1))
        ≤ (8 / 7 : ℝ) * (8 : ℝ) ^ (m - 1) := sum_pow_le (m - 1)
    _ = (8 : ℝ) ^ ((m - 1) + 1) / 7 := by rw [pow_succ]; ring
    _ = (8 : ℝ) ^ m / 7 := by rw [Nat.sub_add_cancel hm]

/-- Each mesh increment term has absolute value at most (π/32ᵐ)·8ⁿ⁺¹. -/
lemma abs_meshIncrementTerm_le
    (j : ℤ) (m n : ℕ) :
    |meshIncrementTerm j m n| ≤
      (Real.pi / (32 : ℝ) ^ m) * (8 : ℝ) ^ (n + 1) := by
  have hpos : 0 < 1 / (32 : ℝ) ^ m := by positivity
  have hend : (j : ℝ) / (32 : ℝ) ^ m + 1 / (32 : ℝ) ^ m =
      ((j + 1 : ℤ) : ℝ) / (32 : ℝ) ^ m := by
    push_cast
    ring
  have hbound := abs_term_differenceQuotient_le n ((j : ℝ) / (32 : ℝ) ^ m)
    (1 / (32 : ℝ) ^ m) hpos
  rw [hend, abs_div, abs_of_pos hpos] at hbound
  have hmul := (div_le_iff₀ hpos).mp hbound
  simpa [meshIncrementTerm, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul

/-- The sum of absolute lower-frequency mesh increments is bounded by their geometric majorant. -/
private lemma mesh_sum_abs_low_modes_le
    (j : ℤ) (m : ℕ) :
    (∑ n ∈ Finset.range (m - 1), |meshIncrementTerm j m n|) ≤
      (Real.pi / (32 : ℝ) ^ m) *
        (∑ n ∈ Finset.range (m - 1), (8 : ℝ) ^ (n + 1)) := by
  calc
    (∑ n ∈ Finset.range (m - 1), |meshIncrementTerm j m n|)
        ≤ ∑ n ∈ Finset.range (m - 1),
            ((Real.pi / (32 : ℝ) ^ m) * (8 : ℝ) ^ (n + 1)) := by
          refine Finset.sum_le_sum ?_
          intro n hn
          exact abs_meshIncrementTerm_le j m n
    _ = (Real.pi / (32 : ℝ) ^ m) *
          (∑ n ∈ Finset.range (m - 1), (8 : ℝ) ^ (n + 1)) := by
          rw [Finset.mul_sum]

/-- The geometric mesh coefficient (π/32ᵐ)·(8ᵐ/7) is at most 1/4ᵐ. -/
private lemma mesh_low_mode_coefficient_le
    (m : ℕ) (hm : 1 ≤ m) :
    (Real.pi / (32 : ℝ) ^ m) * (((8 : ℝ) ^ m) / 7) ≤ 1 / (4 : ℝ) ^ m := by
  have hratio : ((8 : ℝ) ^ m) / ((32 : ℝ) ^ m) = 1 / (4 : ℝ) ^ m := by
    have hdecomp : (32 : ℝ) ^ m = (8 : ℝ) ^ m * (4 : ℝ) ^ m := by
      calc
        (32 : ℝ) ^ m = ((8 : ℝ) * 4) ^ m := by norm_num
        _ = (8 : ℝ) ^ m * (4 : ℝ) ^ m := by rw [mul_pow]
    have h8pow_ne : (8 : ℝ) ^ m ≠ 0 := by positivity
    have h4pow_ne : (4 : ℝ) ^ m ≠ 0 := by positivity
    rw [hdecomp]
    field_simp [h8pow_ne, h4pow_ne]
  have hpi_div7_le_one : Real.pi / 7 ≤ (1 : ℝ) := by
    have hpi_div7_le_four_div7 : Real.pi / 7 ≤ (4 : ℝ) / 7 := by
      nlinarith [Real.pi_lt_four]
    have hfour_div7_le_one : (4 : ℝ) / 7 ≤ (1 : ℝ) := by norm_num
    exact le_trans hpi_div7_le_four_div7 hfour_div7_le_one
  have hpow_nonneg : 0 ≤ 1 / (4 : ℝ) ^ m := by positivity
  have hmul :
      (Real.pi / 7) * (1 / (4 : ℝ) ^ m) ≤ (1 : ℝ) * (1 / (4 : ℝ) ^ m) :=
    mul_le_mul_of_nonneg_right hpi_div7_le_one hpow_nonneg
  calc
    (Real.pi / (32 : ℝ) ^ m) * (((8 : ℝ) ^ m) / 7)
        = (Real.pi / 7) * (((8 : ℝ) ^ m) / ((32 : ℝ) ^ m)) := by ring
    _ = (Real.pi / 7) * (1 / (4 : ℝ) ^ m) := by rw [hratio]
    _ ≤ (1 : ℝ) * (1 / (4 : ℝ) ^ m) := hmul
    _ = 1 / (4 : ℝ) ^ m := by ring

/-- The lower-frequency mesh remainder has absolute value at most 1/4ᵐ for m ≥ 1. -/
lemma abs_sum_meshIncrementTerm_low_le
    (j : ℤ) (m : ℕ) (hm : 1 ≤ m) :
    |∑ n ∈ Finset.range (m - 1), meshIncrementTerm j m n| ≤
      1 / (4 : ℝ) ^ m := by
  have hsumAbs :
      (∑ n ∈ Finset.range (m - 1), |meshIncrementTerm j m n|) ≤
        (Real.pi / (32 : ℝ) ^ m) *
          (∑ n ∈ Finset.range (m - 1), (8 : ℝ) ^ (n + 1)) :=
    mesh_sum_abs_low_modes_le j m
  have hgeom :
      (∑ n ∈ Finset.range (m - 1), (8 : ℝ) ^ (n + 1)) ≤ ((8 : ℝ) ^ m) / 7 :=
    mesh_sum_pow_eight_le m hm
  have hcoeff_nonneg : 0 ≤ Real.pi / (32 : ℝ) ^ m := by positivity
  have hscaled :
      (Real.pi / (32 : ℝ) ^ m) *
          (∑ n ∈ Finset.range (m - 1), (8 : ℝ) ^ (n + 1)) ≤
        (Real.pi / (32 : ℝ) ^ m) * (((8 : ℝ) ^ m) / 7) :=
    mul_le_mul_of_nonneg_left hgeom hcoeff_nonneg
  have hquarter :
      (Real.pi / (32 : ℝ) ^ m) * (((8 : ℝ) ^ m) / 7) ≤ 1 / (4 : ℝ) ^ m :=
    mesh_low_mode_coefficient_le m hm
  have habs :
      |∑ n ∈ Finset.range (m - 1), meshIncrementTerm j m n| ≤
        ∑ n ∈ Finset.range (m - 1), |meshIncrementTerm j m n| := by
    simpa using (Finset.abs_sum_le_sum_abs
      (f := fun n => meshIncrementTerm j m n)
      (s := Finset.range (m - 1)))
  exact le_trans habs (le_trans hsumAbs (le_trans hscaled hquarter))

/-- A term of absolute value 2/4ᵐ perturbed by at most 1/4ᵐ has absolute value at least 1/4ᵐ. -/
private lemma mesh_abs_add_lower_bound
    (m : ℕ) {main error : ℝ}
    (hmain : |main| = 2 / (4 : ℝ) ^ m)
    (herror : |error| ≤ 1 / (4 : ℝ) ^ m) :
    |main + error| ≥ 1 / (4 : ℝ) ^ m := by
  have htri : |main| ≤ |main + error| + |error| := by
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      abs_add_le (main + error) (-error)
  have hmainLe : 2 / (4 : ℝ) ^ m ≤ |main + error| + 1 / (4 : ℝ) ^ m := by
    linarith [hmain, herror, htri]
  have hsub : 2 / (4 : ℝ) ^ m - 1 / (4 : ℝ) ^ m ≤ |main + error| := by
    linarith [hmainLe]
  have hleft : 2 / (4 : ℝ) ^ m - 1 / (4 : ℝ) ^ m = 1 / (4 : ℝ) ^ m := by ring
  linarith [hsub, hleft]

/-- The absolute function increment across any consecutive points of the 32⁻ᵐ mesh is at least 1/4ᵐ for m ≥ 1. -/
theorem mesh_increment_lower_bound
    (j : ℤ) (m : ℕ) (hm : 1 ≤ m) :
    |function (((j + 1 : ℤ) : ℝ) / ((32 : ℝ) ^ m)) -
        function ((j : ℝ) / ((32 : ℝ) ^ m))| ≥
      (1 / ((4 : ℝ) ^ m)) := by
  have hfinite :
      function (((j + 1 : ℤ) : ℝ) / ((32 : ℝ) ^ m)) -
          function ((j : ℝ) / ((32 : ℝ) ^ m)) =
        ∑ n ∈ Finset.range m, meshIncrementTerm j m n :=
    function_sub_eq_sum_meshIncrementTerm j m
  have hsplit :
      (∑ n ∈ Finset.range m, meshIncrementTerm j m n) =
        (∑ n ∈ Finset.range (m - 1), meshIncrementTerm j m n) +
          meshIncrementTerm j m (m - 1) := by
    calc
      (∑ n ∈ Finset.range m, meshIncrementTerm j m n)
          = (∑ n ∈ Finset.range ((m - 1) + 1), meshIncrementTerm j m n) := by
              rw [Nat.sub_add_cancel hm]
      _ = (∑ n ∈ Finset.range (m - 1), meshIncrementTerm j m n) +
            meshIncrementTerm j m (m - 1) :=
            Finset.sum_range_succ (fun n => meshIncrementTerm j m n) (m - 1)
  have hmain :
      |meshIncrementTerm j m (m - 1)| = 2 / (4 : ℝ) ^ m :=
    abs_meshIncrementTerm_main j m hm
  have hlow :
      |∑ n ∈ Finset.range (m - 1), meshIncrementTerm j m n| ≤
        1 / (4 : ℝ) ^ m :=
    abs_sum_meshIncrementTerm_low_le j m hm
  have habs :
      |(∑ n ∈ Finset.range (m - 1), meshIncrementTerm j m n) +
          meshIncrementTerm j m (m - 1)| ≥
        1 / (4 : ℝ) ^ m :=
    by
      have habs' :
          |meshIncrementTerm j m (m - 1) +
              (∑ n ∈ Finset.range (m - 1), meshIncrementTerm j m n)| ≥
            1 / (4 : ℝ) ^ m :=
        mesh_abs_add_lower_bound
          (m := m)
          (main := meshIncrementTerm j m (m - 1))
          (error := ∑ n ∈ Finset.range (m - 1), meshIncrementTerm j m n)
          hmain hlow
      simpa [add_comm] using habs'
  calc
    |function (((j + 1 : ℤ) : ℝ) / ((32 : ℝ) ^ m)) -
        function ((j : ℝ) / ((32 : ℝ) ^ m))|
        = |∑ n ∈ Finset.range m, meshIncrementTerm j m n| := by
            rw [hfinite]
    _ = |(∑ n ∈ Finset.range (m - 1), meshIncrementTerm j m n) +
          meshIncrementTerm j m (m - 1)| := by rw [hsplit]
    _ ≥ 1 / (4 : ℝ) ^ m := habs

/-- The floor of `x₀ · 32^m` determines adjacent mesh points spaced `1 / 32^m` apart
that bracket `x₀`, with strict inequality at the upper endpoint. -/
private lemma mesh_bracket
    (x₀ : ℝ) (m : ℕ) :
    let j : ℤ := Int.floor (x₀ * (32 : ℝ) ^ m)
    let a : ℝ := (j : ℝ) / ((32 : ℝ) ^ m)
    let b : ℝ := ((j + 1 : ℤ) : ℝ) / ((32 : ℝ) ^ m)
    a ≤ x₀ ∧ x₀ < b ∧ b - a = 1 / ((32 : ℝ) ^ m) := by
  dsimp
  set p : ℝ := (32 : ℝ) ^ m
  have hp_pos : 0 < p := by
    dsimp [p]
    positivity
  have hfloor_le : ((Int.floor (x₀ * p) : ℤ) : ℝ) ≤ x₀ * p := by
    exact Int.floor_le (x₀ * p)
  have hlt_floor_add : x₀ * p < ((Int.floor (x₀ * p) : ℤ) : ℝ) + 1 := by
    exact Int.lt_floor_add_one (x₀ * p)
  have ha_le : ((Int.floor (x₀ * p) : ℤ) : ℝ) / p ≤ x₀ := by
    exact (div_le_iff₀ hp_pos).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hfloor_le)
  have hx_lt_b : x₀ < (((Int.floor (x₀ * p) + 1 : ℤ) : ℝ) / p) := by
    have hlt' : x₀ * p < (((Int.floor (x₀ * p) + 1 : ℤ) : ℝ)) := by
      simpa [Int.cast_add, Int.cast_one, add_assoc, add_comm, add_left_comm] using hlt_floor_add
    exact (lt_div_iff₀ hp_pos).2 hlt'
  have hsub : (((Int.floor (x₀ * p) + 1 : ℤ) : ℝ) / p) - (((Int.floor (x₀ * p) : ℤ) : ℝ) / p) =
      1 / p := by
    have hcast_add :
        (((Int.floor (x₀ * p) + 1 : ℤ) : ℝ)) = ((Int.floor (x₀ * p) : ℤ) : ℝ) + 1 := by
      simp
    rw [hcast_add]
    ring
  exact ⟨ha_le, hx_lt_b, by simpa [p] using hsub⟩

/-- For every natural exponent `m`, the ratio `8^m / 32^m` is `1 / 4^m`. -/
private lemma pow_eight_div_pow_thirty_two
    (m : ℕ) :
    ((8 : ℝ) ^ m) / ((32 : ℝ) ^ m) = 1 / ((4 : ℝ) ^ m) := by
  have hdecomp : (32 : ℝ) ^ m = (8 : ℝ) ^ m * (4 : ℝ) ^ m := by
    calc
      (32 : ℝ) ^ m = ((8 : ℝ) * (4 : ℝ)) ^ m := by norm_num
      _ = (8 : ℝ) ^ m * (4 : ℝ) ^ m := by rw [mul_pow]
  have h8pow_ne : (8 : ℝ) ^ m ≠ 0 := by positivity
  have h4pow_ne : (4 : ℝ) ^ m ≠ 0 := by positivity
  calc
    ((8 : ℝ) ^ m) / ((32 : ℝ) ^ m)
        = ((8 : ℝ) ^ m) / ((8 : ℝ) ^ m * (4 : ℝ) ^ m) := by rw [hdecomp]
    _ = 1 / ((4 : ℝ) ^ m) := by field_simp [h8pow_ne, h4pow_ne]

/-- A function increment of absolute value at least `1 / (2 · 4^m)` over a positive
distance at most `1 / 32^m` gives an absolute secant quotient at least `8^m / 2`. -/
private lemma abs_secant_lower_bound
    (x₀ y : ℝ) (m : ℕ)
    (hnum : 1 / (2 * (4 : ℝ) ^ m) ≤
      |function y - function x₀|)
    (hdist_pos : 0 < |y - x₀|)
    (hdist_le : |y - x₀| ≤ 1 / ((32 : ℝ) ^ m)) :
    (8 : ℝ) ^ m / 2 ≤
      |(function y - function x₀) / (y - x₀)| := by
  have hcoeff_nonneg : 0 ≤ (8 : ℝ) ^ m / 2 := by positivity
  have hmul_dist :
      ((8 : ℝ) ^ m / 2) * |y - x₀| ≤ ((8 : ℝ) ^ m / 2) * (1 / ((32 : ℝ) ^ m)) :=
    mul_le_mul_of_nonneg_left hdist_le hcoeff_nonneg
  have hmul_target :
      ((8 : ℝ) ^ m / 2) * (1 / ((32 : ℝ) ^ m)) = 1 / (2 * (4 : ℝ) ^ m) := by
    calc
      ((8 : ℝ) ^ m / 2) * (1 / ((32 : ℝ) ^ m))
          = (((8 : ℝ) ^ m) / ((32 : ℝ) ^ m)) / 2 := by ring
      _ = (1 / ((4 : ℝ) ^ m)) / 2 := by
            rw [pow_eight_div_pow_thirty_two m]
      _ = 1 / (2 * (4 : ℝ) ^ m) := by ring
  have hmul_num :
      ((8 : ℝ) ^ m / 2) * |y - x₀| ≤ |function y - function x₀| :=
    by
      calc
        ((8 : ℝ) ^ m / 2) * |y - x₀| ≤ ((8 : ℝ) ^ m / 2) * (1 / ((32 : ℝ) ^ m)) := hmul_dist
        _ = 1 / (2 * (4 : ℝ) ^ m) := hmul_target
        _ ≤ |function y - function x₀| := hnum
  have hquo :
      (8 : ℝ) ^ m / 2 ≤
        |function y - function x₀| / |y - x₀| :=
    (le_div_iff₀ hdist_pos).2 hmul_num
  have habs_div :
      |(function y - function x₀) / (y - x₀)| =
        |function y - function x₀| / |y - x₀| := by
    rw [abs_div]
  calc
    (8 : ℝ) ^ m / 2 ≤
        |function y - function x₀| / |y - x₀| := hquo
    _ = |(function y - function x₀) / (y - x₀)| := by
          symm
          exact habs_div

/-- At each real point `x₀` and natural scale `m ≥ 1`, the Weierstrass cosine series
has a secant from `x₀` to a point at positive distance at most `1 / 32^m`
whose slope has absolute value at least `8^m / 2`. -/
theorem exists_large_local_secant
    (x₀ : ℝ) (m : ℕ) (hm : 1 ≤ m) :
    ∃ y : ℝ,
      0 < |y - x₀| ∧
      |y - x₀| ≤ 1 / ((32 : ℝ) ^ m) ∧
      (8 : ℝ) ^ m / 2 ≤
        |((function y - function x₀) / (y - x₀))| := by
  let j : ℤ := Int.floor (x₀ * (32 : ℝ) ^ m)
  let a : ℝ := (j : ℝ) / ((32 : ℝ) ^ m)
  let b : ℝ := ((j + 1 : ℤ) : ℝ) / ((32 : ℝ) ^ m)
  have hgrid := mesh_bracket x₀ m
  dsimp [j, a, b] at hgrid
  rcases hgrid with ⟨ha_le, hx_lt_b, hgap⟩
  have hinc :
      |function b - function a| ≥ 1 / ((4 : ℝ) ^ m) := by
    simpa [a, b, j] using mesh_increment_lower_bound j m hm
  have htri :
      |function b - function a| ≤
        |function b - function x₀| +
          |function x₀ - function a| := by
    have hdecomp :
        function b - function a =
          (function b - function x₀) +
            (function x₀ - function a) := by ring
    rw [hdecomp]
    exact abs_add_le _ _
  have hsum :
      1 / ((4 : ℝ) ^ m) ≤
        |function b - function x₀| +
          |function x₀ - function a| :=
    le_trans hinc htri
  by_cases hb_large :
      1 / (2 * (4 : ℝ) ^ m) ≤ |function b - function x₀|
  · have hdist_pos : 0 < |b - x₀| := by
      have hbx_pos : 0 < b - x₀ := sub_pos.mpr hx_lt_b
      simpa [abs_of_pos hbx_pos] using hbx_pos
    have hdist_le : |b - x₀| ≤ 1 / ((32 : ℝ) ^ m) := by
      have hb_ge : x₀ ≤ b := le_of_lt hx_lt_b
      have hbxa_le : b - x₀ ≤ b - a := by linarith [ha_le]
      have hbx_nonneg : 0 ≤ b - x₀ := sub_nonneg.mpr hb_ge
      calc
        |b - x₀| = b - x₀ := abs_of_nonneg hbx_nonneg
        _ ≤ b - a := hbxa_le
        _ = 1 / ((32 : ℝ) ^ m) := hgap
    have hslope :
        (8 : ℝ) ^ m / 2 ≤
          |((function b - function x₀) / (b - x₀))| :=
      abs_secant_lower_bound
        x₀ b m hb_large hdist_pos hdist_le
    exact ⟨b, hdist_pos, hdist_le, hslope⟩
  · have hb_lt :
      |function b - function x₀| < 1 / (2 * (4 : ℝ) ^ m) :=
      lt_of_not_ge hb_large
    have ha_large :
        1 / (2 * (4 : ℝ) ^ m) ≤ |function x₀ - function a| := by
      set q : ℝ := 1 / ((4 : ℝ) ^ m)
      set t : ℝ := |function b - function x₀|
      have hsum' : q ≤ t + |function x₀ - function a| := by
        simpa [q, t] using hsum
      have hq_eq : 1 / (2 * (4 : ℝ) ^ m) = q / 2 := by
        dsimp [q]
        ring
      have ht_lt : t < q / 2 := by
        rw [← hq_eq]
        exact hb_lt
      have hqhalf_le : q / 2 ≤ |function x₀ - function a| := by
        linarith [hsum', ht_lt]
      simpa [hq_eq] using hqhalf_le
    have hhalf_pos : 0 < 1 / (2 * (4 : ℝ) ^ m) := by positivity
    have ha_pos_val : 0 < |function x₀ - function a| :=
      lt_of_lt_of_le hhalf_pos ha_large
    have hxa_ne : x₀ ≠ a := by
      intro hxa
      have hzero : |function x₀ - function a| = 0 := by
        simp [hxa]
      linarith [ha_pos_val, hzero]
    have hax_ne : a ≠ x₀ := by
      intro hax
      exact hxa_ne hax.symm
    have ha_lt_x : a < x₀ := lt_of_le_of_ne ha_le hax_ne
    have hdist_pos : 0 < |a - x₀| := by
      have hneg : a - x₀ < 0 := sub_neg.mpr ha_lt_x
      have habs : |a - x₀| = x₀ - a := by
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using abs_of_neg hneg
      have hpos : 0 < x₀ - a := sub_pos.mpr ha_lt_x
      simpa [habs] using hpos
    have hdist_le : |a - x₀| ≤ 1 / ((32 : ℝ) ^ m) := by
      have hxb_ge : x₀ ≤ b := le_of_lt hx_lt_b
      have hxa_le : x₀ - a ≤ b - a := by linarith
      have hneg : a - x₀ < 0 := sub_neg.mpr ha_lt_x
      have habs : |a - x₀| = x₀ - a := by
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using abs_of_neg hneg
      calc
        |a - x₀| = x₀ - a := habs
        _ ≤ b - a := hxa_le
        _ = 1 / ((32 : ℝ) ^ m) := hgap
    have ha_large' :
        1 / (2 * (4 : ℝ) ^ m) ≤ |function a - function x₀| := by
      simpa [abs_sub_comm] using ha_large
    have hslope :
        (8 : ℝ) ^ m / 2 ≤
          |((function a - function x₀) / (a - x₀))| :=
      abs_secant_lower_bound
        x₀ a m ha_large' hdist_pos hdist_le
    exact ⟨a, hdist_pos, hdist_le, hslope⟩

end Weierstrass
