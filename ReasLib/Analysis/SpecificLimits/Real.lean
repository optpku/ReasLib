/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import ReasLib.Analysis.Real.Sequence
public import ReasLib.Analysis.SpecialFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public import Mathlib.Analysis.Real.Sqrt

public import Mathlib.Tactic.FieldSimp

public import Mathlib.Tactic.NormNum

public import Mathlib.Topology.Order.IsLUB
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Order.Monotone.Basic

/-!
# Specific limits of real functions and sequences

At positive infinity, `1 / (|x| + 1)` tends to zero, `(1 + x ^ 2) / (1 + x)`
diverges to positive infinity, and `-x ^ 2 + x` tends to negative infinity.
The last limit makes the exponential of that quadratic tend to zero.

The sequence results include reciprocal square-root bounds, convergence of
`(n ^ 2 + 1) / (n ^ 2 + n)` to one, and convergence of `2 ^ n / n!` to zero
with vanishing successive-term ratio. The positive `n`th roots of `n` also
converge to one.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Sections 2.1, 2.2, and 3.5.
-/

@[expose] public section

open Filter

namespace Real

/-- The reciprocal of `|x| + 1` tends to zero as a real variable tends to
positive or negative infinity. -/
lemma tendsto_one_div_abs_add_one :
    Tendsto (fun x : ℝ => (1 : ℝ) / (|x| + 1)) atTop (nhds 0) ∧
      Tendsto (fun x : ℝ => (1 : ℝ) / (|x| + 1)) atBot (nhds 0) := by
  constructor
  · have h_abs : Tendsto (fun x : ℝ => |x|) atTop atTop := tendsto_abs_atTop_atTop
    have h_abs_add_one : Tendsto (fun x : ℝ => |x| + 1) atTop atTop := by
      refine Filter.tendsto_atTop.2 ?_
      intro B
      have h_event := (Filter.tendsto_atTop.1 h_abs) (B - 1)
      refine Filter.mem_of_superset h_event ?_
      intro x hx
      have hx' := add_le_add_right hx (1 : ℝ)
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hx'
    have h_inv := tendsto_inv_atTop_zero.comp h_abs_add_one
    simpa [one_div] using! h_inv
  · have h_abs : Tendsto (fun x : ℝ => |x|) atBot atTop := tendsto_abs_atBot_atTop
    have h_abs_add_one : Tendsto (fun x : ℝ => |x| + 1) atBot atTop := by
      refine Filter.tendsto_atTop.2 ?_
      intro B
      have h_event := (Filter.tendsto_atTop.1 h_abs) (B - 1)
      refine Filter.mem_of_superset h_event ?_
      intro x hx
      have hx' := add_le_add_right hx (1 : ℝ)
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hx'
    have h_inv := tendsto_inv_atTop_zero.comp h_abs_add_one
    simpa [one_div] using! h_inv

/-- For a real number at least one, `(1 + x²) / (1 + x)` is at least `x / 2`. -/
private lemma one_add_sq_div_one_add_lower_bound {x : ℝ} (hx : 1 ≤ x) :
    (1 + x ^ 2) / (1 + x) ≥ x / 2 := by
  have hpos : 0 < 1 + x := by linarith
  have hxquad' : 0 ≤ (x - 1 / 2) ^ 2 + 7 / 4 :=
    add_nonneg (sq_nonneg _) (by norm_num)
  have hxquad : 0 ≤ x ^ 2 - x + 2 := by
    convert hxquad' using 1
    · ring
  have hdiff : 2 * (1 + x ^ 2) - x * (1 + x) = x ^ 2 - x + 2 := by ring
  have hxineq : x * (1 + x) ≤ 2 * (1 + x ^ 2) := by
    have hnonneg : 0 ≤ 2 * (1 + x ^ 2) - x * (1 + x) := by
      simpa [hdiff] using hxquad
    exact sub_nonneg.mp hnonneg
  have hxhalf : (x / 2) * (1 + x) ≤ 1 + x ^ 2 := by
    have hxmul :=
      (mul_le_mul_of_nonneg_right hxineq (by norm_num : (0 : ℝ) ≤ (1 / 2)))
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hxmul
  have hne : (1 + x) ≠ 0 := ne_of_gt hpos
  have hxhalf' :
      (x / 2) * (1 + x) ≤ ((1 + x ^ 2) / (1 + x)) * (1 + x) := by
    simpa [div_eq_mul_inv, hne, mul_comm, mul_left_comm, mul_assoc] using hxhalf
  exact le_of_mul_le_mul_right hxhalf' hpos

/-- Half of a real variable eventually exceeds any real bound at positive infinity. -/
private lemma eventually_half_gt_atTop (N : ℝ) :
    (∀ᶠ x : ℝ in atTop, N < x / 2) := by
  refine Filter.eventually_atTop.2 ?_
  refine ⟨2 * (N + 1), ?_⟩
  intro x hx
  have hx_half : N + 1 ≤ x / 2 := by
    have hx_mul : (N + 1) * 2 ≤ x := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hx
    have hx_mul' :
        ((N + 1) * 2) * (1 / 2) ≤ x * (1 / 2) :=
      mul_le_mul_of_nonneg_right hx_mul (by norm_num : (0 : ℝ) ≤ (1 / 2))
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hx_mul'
  have hNlt : N < N + 1 := by linarith
  exact hNlt.trans_le hx_half

/-- The function `x ↦ (1 + x²) / (1 + x)` tends to positive infinity at positive infinity. -/
lemma tendsto_one_add_sq_div_one_add_atTop :
    Tendsto (fun x : ℝ => (1 + x ^ 2) / (1 + x)) atTop (atTop : Filter ℝ) := by
  refine Filter.tendsto_atTop.2 ?_
  intro N
  have h_ge_one : ∀ᶠ x : ℝ in atTop, 1 ≤ x := by
    refine Filter.eventually_atTop.2 ?_
    exact ⟨1, fun x hx => hx⟩
  have h_half := eventually_half_gt_atTop N
  have hNlt : ∀ᶠ x : ℝ in atTop, N < (1 + x ^ 2) / (1 + x) := by
    refine (h_ge_one.and h_half).mono ?_
    intro x hx
    rcases hx with ⟨hx1, hx2⟩
    have hx_lower := one_add_sq_div_one_add_lower_bound hx1
    exact hx2.trans_le hx_lower
  refine hNlt.mono ?_
  intro x hx
  exact le_of_lt hx

/-- For any real bound `M`, the quadratic expression `-x^2 + x` is eventually below `M`
along `Filter.atTop`. -/
private lemma eventually_neg_sq_add_le (M : ℝ) :
    (∀ᶠ x : ℝ in atTop, -x ^ 2 + x ≤ M) := by
  refine Filter.eventually_atTop.2 ?_
  refine ⟨|M| + 1, ?_⟩
  intro x hx
  have h_abs_le : |M| ≤ x - 1 := by
    have hx' := sub_le_sub_right hx (1 : ℝ)
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hx'
  have hx_nonneg : 0 ≤ x := by
    have hB : 0 ≤ |M| + 1 := by
      exact add_nonneg (abs_nonneg M) (by norm_num)
    exact hB.trans hx
  have hx_mul₁ :
      (|M| + 1) * |M| ≤ x * |M| :=
    mul_le_mul_of_nonneg_right hx (abs_nonneg M)
  have hx_mul₂ :
      x * |M| ≤ x * (x - 1) :=
    mul_le_mul_of_nonneg_left h_abs_le hx_nonneg
  have h_mul : (|M| + 1) * |M| ≤ x * (x - 1) := hx_mul₁.trans hx_mul₂
  have h_abs_le_mul : |M| ≤ (|M| + 1) * |M| := by
    have h_abs_nonneg : 0 ≤ |M| := abs_nonneg M
    have h_one_le : (1 : ℝ) ≤ |M| + 1 := by
      have := h_abs_nonneg
      linarith
    have hmul :=
      mul_le_mul_of_nonneg_left h_one_le h_abs_nonneg
    simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
  have hx_sq : |M| ≤ x ^ 2 - x := by
    calc
      |M| ≤ (|M| + 1) * |M| := h_abs_le_mul
      _ ≤ x * (x - 1) := h_mul
      _ = x ^ 2 - x := by ring
  have hx_neg : -x ^ 2 + x ≤ -|M| := by
    have := neg_le_neg hx_sq
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
  exact hx_neg.trans (neg_abs_le M)

/-- The quadratic polynomial `-x^2 + x` tends to `-∞` along `Filter.atTop`. -/
lemma tendsto_neg_sq_add_atTop_atBot :
    Tendsto (fun x : ℝ => -x ^ 2 + x) atTop atBot := by
  refine Filter.tendsto_atBot.2 ?_
  intro M
  exact eventually_neg_sq_add_le M

/-- The exponential of `-x² + x` tends to zero at positive infinity. -/
lemma tendsto_exp_neg_sq_add_atTop :
    Tendsto (fun x : ℝ => Real.exp (-x ^ 2 + x)) atTop (nhds 0) := by
  exact Real.tendsto_exp_atBot.comp tendsto_neg_sq_add_atTop_atBot

/-- For each natural index, the reciprocal of the product of its successor and its square root lies between zero and the reciprocal successor. -/
lemma inv_mul_sqrt_bounds :
    ∀ n : ℕ,
      0 ≤ (1 : ℝ) / ((n + 1 : ℝ) * Real.sqrt (n + 1)) ∧
        (1 : ℝ) / ((n + 1 : ℝ) * Real.sqrt (n + 1)) ≤ (1 : ℝ) / (n + 1) := by
  intro n
  have hpos_nat : 0 < (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hden_pos :
      0 < (n + 1 : ℝ) * Real.sqrt (n + 1) :=
    mul_pos hpos_nat (Real.sqrt_pos.mpr hpos_nat)
  have h_nonneg :
      0 ≤ (1 : ℝ) / ((n + 1 : ℝ) * Real.sqrt (n + 1)) :=
    le_of_lt (one_div_pos.mpr hden_pos)
  have h_one_le_nat : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
  have h_one_le : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast h_one_le_nat
  have h_sqrt_ge_one : (1 : ℝ) ≤ Real.sqrt (n + 1) := by
    have hmono : Real.sqrt (1 : ℝ) ≤ Real.sqrt (n + 1) :=
      Real.sqrt_le_sqrt h_one_le
    calc
      (1 : ℝ) = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt (n + 1) := hmono
  have hle : (n + 1 : ℝ) ≤ (n + 1 : ℝ) * Real.sqrt (n + 1) := by
    nlinarith
  have h_upper :
      (1 : ℝ) / ((n + 1 : ℝ) * Real.sqrt (n + 1)) ≤ (1 : ℝ) / (n + 1) :=
    one_div_le_one_div_of_le hpos_nat hle
  exact ⟨h_nonneg, h_upper⟩

/-- The reciprocals of the products of positive natural successors and their square roots tend to zero. -/
lemma tendsto_inv_mul_sqrt :
    Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℝ) * Real.sqrt (n + 1)))
      atTop (nhds 0) := by
  exact tendsto_const_nhds.squeeze tendsto_one_div_add_atTop_nhds_zero_nat
    (fun n => (Real.inv_mul_sqrt_bounds n).1) (fun n => (Real.inv_mul_sqrt_bounds n).2)

/-- The ratios of successive absolute values of the sequence `2^n / n!` tend to zero. -/
lemma tendsto_pow_two_over_factorial_ratio :
    Tendsto (fun n : ℕ =>
      |(2 : ℝ) ^ (n + 1) / (Nat.factorial (n + 1))| /
        |(2 : ℝ) ^ n / (Nat.factorial n)|) atTop (nhds 0) := by
  have hpos : ∀ n : ℕ, 0 < (2 : ℝ) ^ n / (Nat.factorial n) := by
    intro n
    have hpow : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) _
    have hfact : 0 < (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.factorial_pos n
    exact div_pos hpow hfact
  have hratio :
      (fun n : ℕ =>
        |(2 : ℝ) ^ (n + 1) / (Nat.factorial (n + 1))| /
          |(2 : ℝ) ^ n / (Nat.factorial n)|) =
        fun n : ℕ => (2 : ℝ) / (n + 1) := by
    funext n
    have hposn : 0 < (2 : ℝ) ^ n / (Nat.factorial n) := hpos n
    have hposn1 : 0 < (2 : ℝ) ^ (n + 1) / (Nat.factorial (n + 1)) :=
      hpos (n + 1)
    have hpow_ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    have hfact_ne : (Nat.factorial n : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero n
    have hfact_succ_ne : (Nat.factorial (n + 1) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (n + 1)
    have hsucc_ne : (n + 1 : ℝ) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero n
    have hpos_abs :
        |(2 : ℝ) ^ n / (Nat.factorial n)| =
          (2 : ℝ) ^ n / (Nat.factorial n) := abs_of_pos hposn
    have hpos_abs1 :
        |(2 : ℝ) ^ (n + 1) / (Nat.factorial (n + 1))| =
          (2 : ℝ) ^ (n + 1) / (Nat.factorial (n + 1)) :=
      abs_of_pos hposn1
    calc
      |(2 : ℝ) ^ (n + 1) / (Nat.factorial (n + 1))| /
          |(2 : ℝ) ^ n / (Nat.factorial n)|
          =
            ((2 : ℝ) ^ (n + 1) / (Nat.factorial (n + 1))) /
              ((2 : ℝ) ^ n / (Nat.factorial n)) := by
                simp [hpos_abs, hpos_abs1]
      _ = (2 : ℝ) / (n + 1) := by
        field_simp [pow_succ, Nat.factorial_succ, hpow_ne, hfact_ne,
          hfact_succ_ne, hsucc_ne]
        simp [Nat.factorial_succ]
        ring
  have hlim : Tendsto (fun n : ℕ => (2 : ℝ) / (n + 1)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds.mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) :
        Tendsto (fun n : ℕ => (2 : ℝ) * (1 / (n + 1))) atTop (nhds (2 * 0)))
  exact hratio ▸ hlim

/-- Every term of the real sequence `2^n / n!` is nonzero. -/
lemma pow_two_over_factorial_nonzero :
    ∀ n : ℕ, (2 : ℝ) ^ n / (Nat.factorial n) ≠ 0 := by
  intro n
  have hpow : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hfact : (Nat.factorial n : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  exact div_ne_zero hpow hfact

/-- The absolute difference between the shifted quadratic fraction and one is its nonnegative rational error. -/
lemma quadratic_fraction_abs_sub_eq (n : ℕ) :
    |((n + 1 : ℝ) ^ 2 + 1) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) - 1| =
      (n : ℝ) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) := by
  have hpos : 0 < ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) := by
    have hpos' : 0 < (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hnonneg : 0 ≤ (n + 1 : ℝ) ^ 2 := sq_nonneg _
    exact add_pos_of_nonneg_of_pos hnonneg hpos'
  have hden_ne : ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) ≠ 0 := ne_of_gt hpos
  have hrewrite :
      ((n + 1 : ℝ) ^ 2 + 1) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) - 1 =
        -((n : ℝ) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ))) := by
    have hnum :
        ((n + 1 : ℝ) ^ 2 + 1) - ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) =
          -(n : ℝ) := by ring
    calc
      ((n + 1 : ℝ) ^ 2 + 1) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) - 1
          = (((n + 1 : ℝ) ^ 2 + 1) - ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ))) /
              ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) := by
              field_simp [hden_ne]
      _ = -(n : ℝ) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) := by simp [hnum]
      _ = -((n : ℝ) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ))) := by ring
  have hnonneg :
      0 ≤ (n : ℝ) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) :=
    div_nonneg (by exact_mod_cast Nat.zero_le n) hpos.le
  calc
    |((n + 1 : ℝ) ^ 2 + 1) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) - 1|
        = |-((n : ℝ) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)))| := by
            simp [hrewrite]
    _ = (n : ℝ) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) := by
      simp [abs_of_nonneg hnonneg]

/-- The absolute error of the shifted quadratic fraction is at most the reciprocal successor. -/
lemma quadratic_fraction_abs_le_inv (n : ℕ) :
    |((n + 1 : ℝ) ^ 2 + 1) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) - 1| ≤
      (1 : ℝ) / (n + 1) := by
  have hpos1 : 0 < (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hpos2 : 0 < (n + 2 : ℝ) := by nlinarith
  have hpos_mul : 0 < (n + 1 : ℝ) * (n + 2) := mul_pos hpos1 hpos2
  have hden_eq :
      ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) = (n + 1 : ℝ) * (n + 2) := by ring
  have hbound :
      (n : ℝ) / ((n + 1 : ℝ) * (n + 2)) ≤ (1 : ℝ) / (n + 1) := by
    have hnonzero1 : (n + 1 : ℝ) ≠ 0 := by nlinarith
    have hnonzero2 : (n + 2 : ℝ) ≠ 0 := by nlinarith
    field_simp [hnonzero1, hnonzero2]
    nlinarith
  calc
    |((n + 1 : ℝ) ^ 2 + 1) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) - 1|
        = (n : ℝ) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ)) :=
      quadratic_fraction_abs_sub_eq n
    _ = (n : ℝ) / ((n + 1 : ℝ) * (n + 2)) := by simp [hden_eq]
    _ ≤ (1 : ℝ) / (n + 1) := hbound

/-- The shifted quadratic fractions `(n² + 1) / (n² + n)` tend to one along the positive natural numbers. -/
lemma tendsto_quadratic_fraction :
    Filter.Tendsto
      (fun n : ℕ =>
        ((n + 1 : ℝ) ^ 2 + 1) / ((n + 1 : ℝ) ^ 2 + (n + 1 : ℝ))) Filter.atTop (nhds 1) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  have hinv : ∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M,
      |(1 : ℝ) / (n + 1) - 0| < ε := by
    simpa only [Real.dist_eq] using
      (Metric.tendsto_atTop.1 (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  rcases hinv ε hε with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  intro n hn
  have hnonneg : 0 ≤ (1 : ℝ) / (n + 1) := by
    have hpos : 0 < (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
    exact div_nonneg (by norm_num) hpos.le
  have hM' : (1 : ℝ) / (n + 1) < ε := by
    have hbound : |(n + 1 : ℝ)⁻¹| < ε := by
      simpa [one_div] using hM n hn
    have hpos_inv : 0 ≤ (n + 1 : ℝ)⁻¹ := by
      have hpos : 0 < (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
      exact inv_nonneg.mpr hpos.le
    have hbound' : (n + 1 : ℝ)⁻¹ < ε := by
      have habs : |(n + 1 : ℝ)⁻¹| = (n + 1 : ℝ)⁻¹ := abs_of_nonneg hpos_inv
      simpa [habs] using hbound
    simpa [one_div] using hbound'
  have hbound := quadratic_fraction_abs_le_inv n
  simpa only [Real.dist_eq] using lt_of_le_of_lt hbound hM'

/-- The reciprocal square roots of natural successors form an antitone sequence with a lower-bounded range and tend to zero. -/
lemma inv_sqrt_nat_succ_properties :
    Antitone (fun n : ℕ => (1 : ℝ) / Real.sqrt (n + 1)) ∧
      BddBelow (Set.range (fun n : ℕ => (1 : ℝ) / Real.sqrt (n + 1))) ∧
        Filter.Tendsto (fun n : ℕ => (1 : ℝ) / Real.sqrt (n + 1)) Filter.atTop (nhds 0) := by
  classical
  set x : ℕ → ℝ := fun n : ℕ => (1 : ℝ) / Real.sqrt (n + 1)
  have hx_mono : Antitone x := by
    apply antitone_nat_of_succ_le
    intro n
    have hle : (n + 1 : ℝ) ≤ n + (1 + 1) := by nlinarith
    have hsqrt : Real.sqrt (n + 1) ≤ Real.sqrt (n + (1 + 1)) :=
      Real.sqrt_le_sqrt hle
    have hpos : 0 < Real.sqrt (n + 1) := by
      have hpos' : 0 < (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
      exact Real.sqrt_pos.2 hpos'
    have hdiv := one_div_le_one_div_of_le hpos hsqrt
    -- `one_div_le_one_div_of_le` gives the desired monotonicity
    simpa [x, Nat.succ_eq_add_one, add_assoc, add_left_comm, add_comm] using hdiv
  have hx_nonneg : ∀ n, 0 ≤ x n := by
    intro n
    dsimp [x]
    have hnonneg : 0 ≤ Real.sqrt (n + 1) := Real.sqrt_nonneg _
    have hpos : 0 ≤ (1 : ℝ) := by norm_num
    exact div_nonneg hpos hnonneg
  -- show `sInf (range x) = 0`
  have hne : (Set.range x).Nonempty := ⟨x 0, ⟨0, rfl⟩⟩
  have hbddBelow : BddBelow (Set.range x) := by
    refine ⟨0, ?_⟩
    intro y hy
    rcases hy with ⟨n, rfl⟩
    simpa using hx_nonneg n
  have hInf := Real.isGLB_sInf hne hbddBelow
  have hconv_inf : Filter.Tendsto x Filter.atTop (nhds (sInf (Set.range x))) :=
    tendsto_atTop_isGLB hx_mono hInf
  have hLower : 0 ∈ lowerBounds (Set.range x) := by
    intro y hy
    rcases hy with ⟨n, rfl⟩
    exact hx_nonneg n
  have hge : 0 ≤ sInf (Set.range x) := hInf.2 hLower
  -- Elements of `range x` get arbitrarily small, so the infimum is at most `0`.
  have hsmall : ∀ ε > 0, ∃ n : ℕ, x n < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε ^ 2)
    have hposεsq : 0 < ε ^ 2 := by nlinarith
    have hpos_div : 0 < (1 / ε ^ 2 : ℝ) := by
      have hpos : 0 < ε ^ 2 := by nlinarith
      have h := inv_pos.mpr hpos
      simpa [one_div] using h
    have hN' : (1 / ε ^ 2 : ℝ) < N + 1 := by
      have hNreal : (1 / ε ^ 2 : ℝ) < N := by exact_mod_cast hN
      linarith
    have hposN1 : 0 < (N + 1 : ℝ) := by exact_mod_cast Nat.succ_pos N
    have hdiv_lt : (1 : ℝ) / (N + 1) < ε ^ 2 := by
      have h := one_div_lt_one_div_of_lt hpos_div hN'
      have hne : (ε ^ 2 : ℝ) ≠ 0 := by nlinarith
      have hrewrite : (1 : ℝ) / (1 / ε ^ 2) = ε ^ 2 := by
        field_simp [hne]
      simpa [hrewrite] using h
    have hxN_sq : (x N) ^ 2 = (1 : ℝ) / (N + 1 : ℝ) := by
      dsimp [x]
      have hnonneg : 0 ≤ (N + 1 : ℝ) := by nlinarith
      have hsqrt_sq : (Real.sqrt (N + 1)) ^ 2 = (N + 1 : ℝ) := by
        simpa using (Real.sq_sqrt hnonneg)
      calc
        ((1 : ℝ) / Real.sqrt (N + 1)) ^ 2
            = (1 : ℝ) ^ 2 / (Real.sqrt (N + 1)) ^ 2 := by
                exact div_pow (1 : ℝ) (Real.sqrt (N + 1)) 2
        _ = (1 : ℝ) / (N + 1 : ℝ) := by
              simp [hsqrt_sq]
    have hsq_lt : (x N) ^ 2 < ε ^ 2 := by simpa [hxN_sq] using hdiv_lt
    have hxN_nonneg := hx_nonneg N
    have hxN_lt : x N < ε := by
      have habs_lt : |x N| < |ε| := (sq_lt_sq).1 hsq_lt
      have hxN_abs : |x N| = x N := abs_of_nonneg hxN_nonneg
      have hε_abs : |ε| = ε := abs_of_nonneg hε.le
      simpa [hxN_abs, hε_abs] using habs_lt
    exact ⟨N, hxN_lt⟩
  have hle : sInf (Set.range x) ≤ 0 := by
    by_contra hpos
    have hεpos : 0 < sInf (Set.range x) / 2 := by linarith
    rcases hsmall _ hεpos with ⟨n, hn⟩
    have hsInf_le : sInf (Set.range x) ≤ x n := (hInf.1) ⟨n, rfl⟩
    have hlt : sInf (Set.range x) < sInf (Set.range x) / 2 :=
      lt_of_le_of_lt hsInf_le hn
    linarith
  have hsInf_eq : sInf (Set.range x) = 0 := le_antisymm hle hge
  have hconv0 : Filter.Tendsto x Filter.atTop (nhds 0) := by
    simpa [hsInf_eq] using hconv_inf
  refine ⟨?_, ?_, ?_⟩
  · simpa [x] using hx_mono
  · simpa [x] using hbddBelow
  · simpa [x] using hconv0

end Real

/-- The reciprocal square-root sequence converges to zero. -/
lemma inv_mul_sqrt_converges_to_zero :
    ConvergesTo
      (fun n : ℕ =>
        (1 : ℝ) / ((n + 1 : ℝ) * Real.sqrt (n + 1))) 0 := by
  refine
    squeeze_converges
      (a := fun _ : ℕ => (0 : ℝ))
      (b := fun n : ℕ => (1 : ℝ) / (n + 1))
      (x :=
        fun n : ℕ => (1 : ℝ) / ((n + 1 : ℝ) * Real.sqrt (n + 1))) (l := 0)
      ?hax ?hxb ?ha ?hb
  · intro n
    exact (Real.inv_mul_sqrt_bounds n).1
  · intro n
    exact (Real.inv_mul_sqrt_bounds n).2
  · simpa using (constant_seq_converges (0 : ℝ))
  · simpa using inv_nat_converges_to_zero

/-- The successive absolute-term ratio of `2^n / n!` converges to zero. -/
lemma pow_two_over_factorial_ratio_limit :
    ConvergesTo
      (fun n : ℕ =>
        |(2 : ℝ) ^ (n + 1) / (Nat.factorial (n + 1))| /
          |(2 : ℝ) ^ n / (Nat.factorial n)|) 0 := by
  have hpos : ∀ n : ℕ, 0 < (2 : ℝ) ^ n / (Nat.factorial n) := by
    intro n
    have hpow : 0 < (2 : ℝ) ^ n := pow_pos (by norm_num) _
    have hfact : 0 < (Nat.factorial n : ℝ) := by
      exact_mod_cast Nat.factorial_pos n
    exact div_pos hpow hfact
  have hratio :
      (fun n : ℕ =>
        |(2 : ℝ) ^ (n + 1) / (Nat.factorial (n + 1))| /
          |(2 : ℝ) ^ n / (Nat.factorial n)|) =
        fun n : ℕ => (2 : ℝ) / (n + 1) := by
    funext n
    have hposn : 0 < (2 : ℝ) ^ n / (Nat.factorial n) := hpos n
    have hposn1 : 0 < (2 : ℝ) ^ (n + 1) / (Nat.factorial (n + 1)) :=
      hpos (n + 1)
    have hpow_ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    have hfact_ne : (Nat.factorial n : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero n
    have hfact_succ_ne : (Nat.factorial (n + 1) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (n + 1)
    have hsucc_ne : (n + 1 : ℝ) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero n
    have hpos_abs :
        |(2 : ℝ) ^ n / (Nat.factorial n)| =
          (2 : ℝ) ^ n / (Nat.factorial n) := abs_of_pos hposn
    have hpos_abs1 :
        |(2 : ℝ) ^ (n + 1) / (Nat.factorial (n + 1))| =
          (2 : ℝ) ^ (n + 1) / (Nat.factorial (n + 1)) :=
      abs_of_pos hposn1
    calc
      |(2 : ℝ) ^ (n + 1) / (Nat.factorial (n + 1))| /
          |(2 : ℝ) ^ n / (Nat.factorial n)|
          =
            ((2 : ℝ) ^ (n + 1) / (Nat.factorial (n + 1))) /
              ((2 : ℝ) ^ n / (Nat.factorial n)) := by
                simp [hpos_abs, hpos_abs1]
      _ = (2 : ℝ) / (n + 1) := by
        field_simp [pow_succ, Nat.factorial_succ, hpow_ne, hfact_ne,
          hfact_succ_ne, hsucc_ne]
        simp [Nat.factorial_succ]
        ring
  have hlim_inv : ConvergesTo (fun n : ℕ => (1 : ℝ) / (n + 1)) 0 :=
    inv_nat_converges_to_zero
  have hconst : ConvergesTo (fun _ : ℕ => (2 : ℝ)) 2 :=
    constant_seq_converges 2
  have hlim :
      ConvergesTo (fun n : ℕ => (2 : ℝ) / (n + 1)) 0 := by
    have hmul := limit_mul_of_convergent hconst hlim_inv
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hmul
  exact hratio ▸ hlim

/-- The sequence `2^n / n!` converges to zero. -/
lemma pow_two_over_factorial_converges_to_zero :
    ConvergesTo (fun n : ℕ => (2 : ℝ) ^ n / (Nat.factorial n)) 0 := by
  have hx_ne := Real.pow_two_over_factorial_nonzero
  have hratio := pow_two_over_factorial_ratio_limit
  have htest :=
      (ratio_test_for_sequences
          (x := fun n : ℕ => (2 : ℝ) ^ n / (Nat.factorial n))
          (L := 0) hx_ne hratio).1
  have hconv := htest (by norm_num)
  simpa using hconv

/-- The positive real sequence `((n + 1) : ℝ) ^ (1 / (n + 1))`, expressed using real powers, converges to one. -/
lemma nth_root_sequence_converges_to_one :
    ConvergesTo (fun n : ℕ => ((n + 1 : ℝ)).rpow (1 / (n + 1 : ℝ))) 1 := by
  -- auxiliary ratio computation
  have n_over_one_plus_eps_ratio_limit (ε : ℝ) (hε : 0 < ε) :
      ConvergesTo
        (fun n : ℕ =>
          |((n + 2 : ℝ) / ((1 + ε) ^ (n + 2)))| /
            |((n + 1 : ℝ) / ((1 + ε) ^ (n + 1)))|)
        (1 / (1 + ε)) := by
    have hbase_pos : 0 < 1 + ε := by linarith
    have hpos : ∀ n : ℕ, 0 < (n + 1 : ℝ) / ((1 + ε) ^ (n + 1)) := by
      intro n
      have hnum : 0 < (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hden : 0 < (1 + ε) ^ (n + 1) := pow_pos hbase_pos _
      exact div_pos hnum hden
    have hratio :
        (fun n : ℕ =>
          |((n + 2 : ℝ) / ((1 + ε) ^ (n + 2)))| /
            |((n + 1 : ℝ) / ((1 + ε) ^ (n + 1)))|)
          =
            fun n : ℕ =>
              ((n + 2 : ℝ) / (n + 1)) * (1 / (1 + ε)) := by
      funext n
      have hpos_n : 0 < (n + 1 : ℝ) / ((1 + ε) ^ (n + 1)) := hpos n
      have hpos_succ : 0 < (n + 2 : ℝ) / ((1 + ε) ^ (n + 2)) := by
        have hnum : 0 < (n + 2 : ℝ) := by exact_mod_cast Nat.succ_pos (n + 1)
        have hden : 0 < (1 + ε) ^ (n + 2) := pow_pos hbase_pos _
        exact div_pos hnum hden
      have hden_ne : (n + 1 : ℝ) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero n
      have hbase_ne : (1 + ε) ≠ 0 := by linarith
      have hpow_ne : ((1 + ε) ^ (n + 1)) ≠ 0 := pow_ne_zero _ hbase_ne
      have hpow_ne' : ((1 + ε) ^ (n + 2)) ≠ 0 := pow_ne_zero _ hbase_ne
      have hpos_abs :
          |((n + 1 : ℝ) / ((1 + ε) ^ (n + 1)))| =
            (n + 1 : ℝ) / ((1 + ε) ^ (n + 1)) :=
        abs_of_pos hpos_n
      have hpos_abs_succ :
          |((n + 2 : ℝ) / ((1 + ε) ^ (n + 2)))| =
            (n + 2 : ℝ) / ((1 + ε) ^ (n + 2)) :=
        abs_of_pos hpos_succ
      calc
        |((n + 2 : ℝ) / ((1 + ε) ^ (n + 2)))| /
            |((n + 1 : ℝ) / ((1 + ε) ^ (n + 1)))|
            =
              ((n + 2 : ℝ) / ((1 + ε) ^ (n + 2))) /
                ((n + 1 : ℝ) / ((1 + ε) ^ (n + 1))) := by
                  simp [hpos_abs, hpos_abs_succ]
        _ = ((n + 2 : ℝ) / (n + 1)) * (1 / (1 + ε)) := by
          field_simp [hden_ne, hpow_ne, hpow_ne', hbase_ne, pow_succ,
            mul_comm, mul_left_comm, mul_assoc]
          ring
    have hinv : ConvergesTo (fun n : ℕ => (1 : ℝ) / (n + 1)) 0 :=
      inv_nat_converges_to_zero
    have hconst1 : ConvergesTo (fun _ : ℕ => (1 : ℝ)) 1 :=
      constant_seq_converges 1
    have hsum :
        ConvergesTo (fun n : ℕ => 1 + (1 : ℝ) / (n + 1)) 1 :=
      by
        have h := limit_add_of_convergent hconst1 hinv
        simpa using h
    have hfun :
        (fun n : ℕ => (n + 2 : ℝ) / (n + 1)) =
          fun n : ℕ => 1 + (1 : ℝ) / (n + 1) := by
      funext n
      have hden_ne : (n + 1 : ℝ) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero n
      have hcalc : (n + 2 : ℝ) / (n + 1) = 1 + 1 / (n + 1) := by
        field_simp [hden_ne]
        ring
      simpa using hcalc
    have hlim_ratio :
        ConvergesTo (fun n : ℕ => (n + 2 : ℝ) / (n + 1)) 1 := by
      simpa [hfun] using hsum
    have hconst :
        ConvergesTo (fun _ : ℕ => (1 : ℝ) / (1 + ε)) (1 / (1 + ε)) :=
      constant_seq_converges _
    have hfinal := limit_mul_of_convergent hlim_ratio hconst
    simpa [hratio, one_mul, mul_comm, mul_left_comm, mul_assoc] using hfinal
  -- the sequence `(n + 1)/(1 + ε)^(n + 1)` tends to `0`
  have n_over_one_plus_eps_converges_to_zero (ε : ℝ) (hε : 0 < ε) :
      ConvergesTo (fun n : ℕ => (n + 1 : ℝ) / ((1 + ε) ^ (n + 1))) 0 := by
    have hx_ne : ∀ n : ℕ,
        (n + 1 : ℝ) / ((1 + ε) ^ (n + 1)) ≠ 0 := by
      intro n
      have hnum : (n + 1 : ℝ) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero n
      have hbase_ne : (1 + ε) ≠ 0 := by linarith
      have hden : ((1 + ε) ^ (n + 1)) ≠ 0 := pow_ne_zero _ hbase_ne
      exact div_ne_zero hnum hden
    have hratio := n_over_one_plus_eps_ratio_limit ε hε
    have hratio' :
        ConvergesTo
          (fun n : ℕ =>
            |(((n + 1 : ℝ) + 1) / ((1 + ε) ^ (n + 1 + 1)))| /
              |((n + 1 : ℝ) / ((1 + ε) ^ (n + 1)))|)
          (1 / (1 + ε)) := by
      simpa [Nat.cast_add, Nat.cast_one, Nat.add_assoc, one_add_one_eq_two,
        add_comm, add_left_comm, add_assoc] using hratio
    have htest :=
        (ratio_test_for_sequences
            (x := fun n : ℕ => (n + 1 : ℝ) / ((1 + ε) ^ (n + 1)))
            (L := 1 / (1 + ε)) hx_ne
            (by
              simpa [Nat.cast_succ, Nat.succ_eq_add_one, add_comm, add_left_comm,
                add_assoc] using hratio')).1
    have hlt : 1 / (1 + ε) < 1 := by
      have hpos : 0 < (1 : ℝ) := by norm_num
      have hlt' : (1 : ℝ) < 1 + ε := by linarith
      have h := one_div_lt_one_div_of_lt hpos hlt'
      simpa using h
    exact htest hlt
  -- eventual upper bound `((n+1)^(1/(n+1))) < 1 + ε`
  have nth_root_eventually_lt_one_plus_eps (ε : ℝ) (hε : 0 < ε) :
      ∃ M : ℕ,
        ∀ n ≥ M, ((n + 1 : ℝ)).rpow (1 / (n + 1 : ℝ)) < 1 + ε := by
    have hconv := n_over_one_plus_eps_converges_to_zero ε hε
    rcases hconv 1 (by norm_num) with ⟨M, hM⟩
    refine ⟨M, ?_⟩
    intro n hn
    have hbound : (n + 1 : ℝ) / ((1 + ε) ^ (n + 1)) < 1 := by
      have habs := hM n hn
      have hpos :
          (n + 1 : ℝ) / ((1 + ε) ^ (n + 1)) - 0 <
            (1 : ℝ) := (abs_lt.mp habs).2
      simpa using hpos
    have hden_pos : 0 < (1 + ε) ^ (n + 1) := pow_pos (by linarith) _
    have hden_ne : (1 + ε) ^ (n + 1) ≠ 0 := by
      exact pow_ne_zero _ (by linarith : (1 + ε) ≠ 0)
    have hlt : (n + 1 : ℝ) < (1 + ε) ^ (n + 1) := by
      have h := hbound
      have hden_ne' := hden_ne
      field_simp [hden_ne'] at h
      simpa [one_mul] using h
    have hexp_pos : 0 < (1 / (n + 1 : ℝ)) := by
      have hpos : 0 < (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
      simpa [one_div] using inv_pos.mpr hpos
    have hbase_nonneg : 0 ≤ (n + 1 : ℝ) := by
      exact_mod_cast Nat.zero_le (n + 1)
    have hroot_lt :
        ((n + 1 : ℝ)).rpow (1 / (n + 1 : ℝ)) <
          ((1 + ε) ^ (n + 1 : ℕ) : ℝ).rpow (1 / (n + 1 : ℝ)) :=
      Real.rpow_lt_rpow hbase_nonneg hlt hexp_pos
    have hpow_rpow :
        ((1 + ε) ^ (n + 1 : ℕ) : ℝ).rpow (1 / (n + 1 : ℝ)) =
          1 + ε := by
      have hnonneg : 0 ≤ 1 + ε := by linarith
      have hne : (n + 1 : ℕ) ≠ 0 := by exact Nat.succ_ne_zero n
      simpa [one_div] using
        (Real.pow_rpow_inv_natCast (x := 1 + ε) (hx := hnonneg) (hn := hne))
    have hroot_lt' :
        ((n + 1 : ℝ)).rpow (1 / (n + 1 : ℝ)) < 1 + ε := by
      linarith
    exact hroot_lt'
  -- basic lower bound `((n+1)^(1/(n+1))) ≥ 1`
  have nth_root_ge_one :
      ∀ n : ℕ, 1 ≤ ((n + 1 : ℝ)).rpow (1 / (n + 1 : ℝ)) := by
    intro n
    have hbase : 1 ≤ (n + 1 : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hexp_nonneg :
        0 ≤ (1 / (n + 1 : ℝ)) := by
      have hpos : 0 < (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
      have hinv : 0 ≤ (1 : ℝ) / (n + 1) := le_of_lt (one_div_pos.mpr hpos)
      simpa using hinv
    exact Real.one_le_rpow hbase hexp_nonneg
  -- assemble the two-sided bounds
  intro ε hε
  rcases nth_root_eventually_lt_one_plus_eps ε hε with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  intro n hn
  have hlower : 1 ≤ ((n + 1 : ℝ)).rpow (1 / (n + 1 : ℝ)) := nth_root_ge_one n
  have hupper : ((n + 1 : ℝ)).rpow (1 / (n + 1 : ℝ)) < 1 + ε := hM n hn
  have hnonneg :
      0 ≤ ((n + 1 : ℝ)).rpow (1 / (n + 1 : ℝ)) - 1 :=
    sub_nonneg.mpr hlower
  have hlt : ((n + 1 : ℝ)).rpow (1 / (n + 1 : ℝ)) - 1 < ε := by
    linarith
  have habs :
      |((n + 1 : ℝ)).rpow (1 / (n + 1 : ℝ)) - 1| =
        ((n + 1 : ℝ)).rpow (1 / (n + 1 : ℝ)) - 1 :=
    abs_of_nonneg hnonneg
  have hfinal : |((n + 1 : ℝ)).rpow (1 / (n + 1 : ℝ)) - 1| < ε := by
    linarith
  simpa using hfinal

