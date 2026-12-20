/-
Project repository: https://github.com/optpku/ReasLib
-/


/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
-/

module

public import ReasLib.Analysis.SpecialFunctions.Pow
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Ring.Unbundled.Basic
public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Quadratic step recurrences for scalar sequences

For a scalar sequence `a : ℕ → ℝ` and a positive parameter `γ > 0` satisfying the quadratic-step
recurrence inequality `a k - a (k + 1) ≥ (1 / γ) * (a (k + 1)) ^ 2`, this module develops the
halving and strict-half-ratio step counts together with their geometric and sublinear prefix
bounds. For the current-term-square recurrence
`a k - a (k + 1) ≥ (1 / γ) * (a k) ^ 2`, it proves a reciprocal-increment estimate and the
sublinear bound `a k ≤ γ / k` at every positive index.
-/

namespace QuadraticStepRecurrence

noncomputable section

/-- The number of indices `k < m` at which the step `a (k + 1)` reaches at most half of `a k`. -/
public abbrev halvingCount (a : ℕ → ℝ) (m : ℕ) : ℕ :=
  ((Finset.range m).filter fun k ↦ a (k + 1) ≤ a k / 2).card

/-- The number of indices `k < m` at which `a k / 2` lies strictly below `a (k + 1)`. -/
public abbrev strictHalfRatioCount (a : ℕ → ℝ) (m : ℕ) : ℕ :=
  ((Finset.range m).filter fun k ↦ a k / 2 < a (k + 1)).card

/-- A scalar sequence satisfying the quadratic-step recurrence inequality is antitone. -/
public lemma quadratic_step_recurrence_antitone
    {a : ℕ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hstep : ∀ k : ℕ, a k - a (k + 1) ≥ (1 / γ) * (a (k + 1)) ^ 2) :
    Antitone a := by
  -- Each step decreases because the quadratic term in the recurrence is nonnegative.
  have hsucc : ∀ k : ℕ, a (k + 1) ≤ a k := by
    intro k
    have hsq_nonneg : 0 ≤ (1 / γ) * (a (k + 1)) ^ (2 : ℕ) := by
      exact mul_nonneg (one_div_nonneg.mpr hγ.le) (sq_nonneg (a (k + 1)))
    linarith [hstep k]
  exact antitone_nat_of_succ_le hsucc

/-- The halving count gains one exactly when the latest step reaches at most the half ratio. -/
private lemma halvingCount_succ {a : ℕ → ℝ} (m : ℕ) :
    halvingCount a (m + 1) =
      halvingCount a m + if a (m + 1) ≤ a m / 2 then 1 else 0 := by
  classical
  by_cases hm : a (m + 1) ≤ a m / 2
  · rw [halvingCount, halvingCount, Finset.range_add_one, Finset.filter_insert]
    simp [hm]
  · rw [halvingCount, halvingCount, Finset.range_add_one, Finset.filter_insert]
    simp [hm]

/-- The strict half-ratio count gains one exactly when the latest step lies above the half ratio. -/
private lemma strictHalfRatioCount_succ {a : ℕ → ℝ} (m : ℕ) :
    strictHalfRatioCount a (m + 1) =
      strictHalfRatioCount a m + if a m / 2 < a (m + 1) then 1 else 0 := by
  classical
  by_cases hm : a m / 2 < a (m + 1)
  · rw [strictHalfRatioCount, strictHalfRatioCount, Finset.range_add_one, Finset.filter_insert]
    simp [hm]
  · rw [strictHalfRatioCount, strictHalfRatioCount, Finset.range_add_one, Finset.filter_insert]
    simp [hm]

/-- The halving and strict half-ratio counts partition every prefix. -/
private lemma halvingCount_add_strictHalfRatioCount_eq {a : ℕ → ℝ} (m : ℕ) :
    halvingCount a m + strictHalfRatioCount a m = m := by
  classical
  -- The two predicates are exact complements on `ℝ`.
  simpa [halvingCount, strictHalfRatioCount, not_le] using
    ((Finset.range m).card_filter_add_card_filter_not fun k ↦ a (k + 1) ≤ a k / 2)

/-- A strict half-ratio step contributes a uniform lower bound on the reciprocal increment. -/
public lemma reciprocal_increment_ge_one_div_two_gamma_of_strict_half_ratio
    {a : ℕ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hstep : ∀ k : ℕ, a k - a (k + 1) ≥ (1 / γ) * (a (k + 1)) ^ 2)
    (k : ℕ)
    (hak : 0 < a k)
    (hak_succ : 0 < a (k + 1))
    (hhalf : a k / 2 < a (k + 1)) :
    1 / (2 * γ) ≤ 1 / a (k + 1) - 1 / a k := by
  have hγ_ne : γ ≠ 0 := hγ.ne'
  have hrecip :
      1 / a (k + 1) - 1 / a k = (a k - a (k + 1)) / (a k * a (k + 1)) := by
    field_simp [hak.ne', hak_succ.ne']
  rw [hrecip]
  -- Divide the quadratic decrease inequality by the positive denominator.
  have hden_pos : 0 < a k * a (k + 1) := mul_pos hak hak_succ
  have hstep_div :
      ((1 / γ) * (a (k + 1)) ^ (2 : ℕ)) / (a k * a (k + 1)) ≤
        (a k - a (k + 1)) / (a k * a (k + 1)) := by
    exact div_le_div_of_nonneg_right (hstep k) (le_of_lt hden_pos)
  have hsimpl :
      ((1 / γ) * (a (k + 1)) ^ (2 : ℕ)) / (a k * a (k + 1)) =
        (1 / γ) * (a (k + 1) / a k) := by
    field_simp [hak.ne', hak_succ.ne', hγ_ne]
  rw [hsimpl] at hstep_div
  have hratio : (1 / 2 : ℝ) < a (k + 1) / a k := by
    have hhalf' : (1 / 2 : ℝ) * a k < a (k + 1) := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hhalf
    rw [lt_div_iff₀ hak]
    exact hhalf'
  have hleft :
      1 / (2 * γ) = (1 / γ) * (1 / 2 : ℝ) := by
    field_simp [hγ_ne]
  have hratio_mul :
      (1 / γ) * (1 / 2 : ℝ) ≤ (1 / γ) * (a (k + 1) / a k) := by
    exact mul_le_mul_of_nonneg_left hratio.le (one_div_nonneg.mpr hγ.le)
  calc
    1 / (2 * γ) = (1 / γ) * (1 / 2 : ℝ) := hleft
    _ ≤ (1 / γ) * (a (k + 1) / a k) := hratio_mul
    _ ≤ (a k - a (k + 1)) / (a k * a (k + 1)) := hstep_div

/-- Every halving step contributes one factor `1 / 2` to the geometric prefix bound. -/
public lemma geometric_prefix_bound_of_halving_count
    {a : ℕ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hstep : ∀ k : ℕ, a k - a (k + 1) ≥ (1 / γ) * (a (k + 1)) ^ 2)
    (m : ℕ) :
    a m ≤ ((1 / 2 : ℝ) ^ halvingCount a m) * a 0 := by
  -- Induct on the prefix length and record whether the last step halves.
  induction m with
  | zero =>
      simp [halvingCount]
  | succ m ih =>
      have ha_anti := quadratic_step_recurrence_antitone hγ hstep
      -- Make the sequence explicit so the local count recursion elaborates stably.
      have hcount := halvingCount_succ (a := a) m
      by_cases hhalf : a (m + 1) ≤ a m / 2
      · -- A halving step adds one more factor `1 / 2`.
        rw [hcount, ite_eq_left hhalf]
        calc
          a (m + 1) ≤ a m / 2 := hhalf
          _ ≤ (((1 / 2 : ℝ) ^ halvingCount a m) * a 0) / 2 := by
            exact div_le_div_of_nonneg_right ih (by norm_num)
          _ = ((1 / 2 : ℝ) ^ (halvingCount a m + 1)) * a 0 := by
            rw [div_eq_mul_inv, show (2 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num, pow_succ]
            ring
      · -- Otherwise the halving count is unchanged, and monotonicity controls the last step.
        rw [hcount, ite_eq_right hhalf]
        calc
          a (m + 1) ≤ a m := ha_anti (Nat.le_succ m)
          _ ≤ ((1 / 2 : ℝ) ^ halvingCount a m) * a 0 := ih

/-- Every strict half-ratio step contributes a reciprocal increment of size at least `1 / (2γ)`. -/
public lemma reciprocal_prefix_bound_of_strict_half_ratio_count
    {a : ℕ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hstep : ∀ k : ℕ, a k - a (k + 1) ≥ (1 / γ) * (a (k + 1)) ^ 2)
    (m : ℕ) (hm_pos : 0 < a m) :
    (strictHalfRatioCount a m : ℝ) / (2 * γ) ≤ 1 / a m - 1 / a 0 := by
  -- Induct on the prefix length and split according to the final step of the dichotomy.
  induction m with
  | zero =>
      simp [strictHalfRatioCount]
  | succ m ih =>
      have ha_anti := quadratic_step_recurrence_antitone hγ hstep
      -- Make the sequence explicit so the local count recursion elaborates stably.
      have hcount := strictHalfRatioCount_succ (a := a) m
      have hm_prev_pos : 0 < a m := lt_of_lt_of_le hm_pos (ha_anti (Nat.le_succ m))
      by_cases hstrict : a m / 2 < a (m + 1)
      · -- A strict half-ratio step adds one more reciprocal increment.
        have hprefix := ih hm_prev_pos
        have hinc :=
          reciprocal_increment_ge_one_div_two_gamma_of_strict_half_ratio
            hγ hstep m hm_prev_pos hm_pos hstrict
        rw [hcount, ite_eq_left hstrict]
        have hcast :
            ((strictHalfRatioCount a m + 1 : ℕ) : ℝ) / (2 * γ) =
              (strictHalfRatioCount a m : ℝ) / (2 * γ) + 1 / (2 * γ) := by
          rw [Nat.cast_add, Nat.cast_one, add_div]
        rw [hcast]
        linarith
      · -- Without a strict half-ratio step, the count stays fixed and reciprocals still increase.
        rw [hcount, ite_eq_right hstrict]
        have hprefix := ih hm_prev_pos
        have hrecip_mono : 1 / a m ≤ 1 / a (m + 1) := by
          exact one_div_le_one_div_of_le hm_pos (ha_anti (Nat.le_succ m))
        have htarget : 1 / a m - 1 / a 0 ≤ 1 / a (m + 1) - 1 / a 0 := by
          linarith
        exact le_trans hprefix htarget

/-- If the halving and strict half-ratio counts partition a prefix, then at least one of the two
counts is at least half of the prefix length. -/
private lemma half_count_dichotomy_of_partition {h r m : ℕ} (hsum : h + r = m) :
    ((m : ℝ) / 2 ≤ h) ∨ ((m : ℝ) / 2 ≤ r) := by
  -- Cast the exact partition identity to `ℝ` and split by whether the first count already
  -- reaches half of the prefix length.
  have hsum_real : (h : ℝ) + r = m := by
    exact_mod_cast hsum
  by_cases hh : ((m : ℝ) / 2 ≤ h)
  · exact Or.inl hh
  · right
    linarith

/-- Once at least half of the first `m` steps are halving steps, the geometric prefix bound is at
most `((1 / 2) ^ (m / 2)) * a0`. -/
private lemma geometric_branch_le_target_of_halving_count
    {a0 : ℝ} (ha0 : 0 ≤ a0) {h m : ℕ}
    (hhalf : ((m : ℝ) / 2 ≤ h)) :
    ((1 / 2 : ℝ) ^ h) * a0 ≤ ((1 / 2 : ℝ) ^ ((m : ℝ) / 2)) * a0 := by
  -- Since `0 < 1 / 2 < 1`, increasing the exponent only decreases the real power.
  have hpow :
      ((1 / 2 : ℝ) ^ h) ≤ (1 / 2 : ℝ) ^ ((m : ℝ) / 2) := by
    rw [← Real.rpow_natCast (1 / 2 : ℝ) h]
    exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hhalf
  exact mul_le_mul_of_nonneg_right hpow ha0

/-- Once at least half of the first `m` steps are strict half-ratio steps, the reciprocal prefix
bound inverts to the sublinear target `4γ / m`. -/
private lemma sublinear_branch_le_target_of_strict_half_ratio_count
    {γ : ℝ} (hγ : 0 < γ)
    {x : ℝ} (hx : 0 < x) {r m : ℕ} (hm : 1 ≤ m)
    (hhalf : ((m : ℝ) / 2 ≤ r))
    (hrecip : (r : ℝ) / (2 * γ) ≤ 1 / x) :
    x ≤ 4 * γ / (m : ℝ) := by
  -- First convert the count lower bound into the linear estimate `m ≤ 2r`.
  have hm_real_pos : 0 < (m : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (Nat.succ_pos 0) hm)
  have hx_nonneg : 0 ≤ x := le_of_lt hx
  have hγ_pos : 0 < γ := hγ
  have htwoγ_pos : 0 < 2 * γ := by positivity
  have hm_le_two_r : (m : ℝ) ≤ 2 * (r : ℝ) := by
    linarith
  -- Next clear the reciprocal inequality to obtain a direct bound on `r * x`.
  have hr_le_div : (r : ℝ) ≤ (2 * γ) / x := by
    have hdiv := (div_le_iff₀ htwoγ_pos).mp hrecip
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv
  have hrx_le : (r : ℝ) * x ≤ 2 * γ := by
    calc
      (r : ℝ) * x ≤ ((2 * γ) / x) * x := by
        exact mul_le_mul_of_nonneg_right hr_le_div hx_nonneg
      _ = 2 * γ := by
        field_simp [hx.ne']
  -- Finally combine `m ≤ 2r` with the estimate on `r * x` and divide by the positive `m`.
  have hmx_le : (m : ℝ) * x ≤ 4 * γ := by
    calc
      (m : ℝ) * x ≤ (2 * (r : ℝ)) * x := by
        exact mul_le_mul_of_nonneg_right hm_le_two_r hx_nonneg
      _ = 2 * ((r : ℝ) * x) := by ring
      _ ≤ 2 * (2 * γ) := by gcongr
      _ = 4 * γ := by ring
  exact (le_div_iff₀ hm_real_pos).mpr (by simpa [mul_comm, mul_left_comm, mul_assoc] using hmx_le)

/-- For a nonnegative sequence satisfying the quadratic-step recurrence, the value `a n` is bounded
by the maximum of the geometric term `((1 / 2) ^ ((n - 1) / 2)) * a 0` and the sublinear term
`4γ / (n - 1)`. -/
public lemma le_max_geometric_or_sublinear
    {a : ℕ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (ha_nonneg : ∀ k : ℕ, 0 ≤ a k)
    (hstep : ∀ k : ℕ, a k - a (k + 1) ≥ (1 / γ) * (a (k + 1)) ^ 2)
    {n : ℕ} (hn : 2 ≤ n) :
    a n ≤
      max (((1 / 2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 2)) * a 0)
        (4 * γ / ((n - 1 : ℕ) : ℝ)) := by
  -- Route correction: keep the count-partition proof skeleton and isolate the cast-heavy closing
  -- steps into the dedicated branch lemmas above.
  by_cases han_zero : a n = 0
  · -- If the terminal value vanishes, the bound is immediate from the nonnegative sublinear term.
    have hm_nat : 1 ≤ n - 1 := by
      omega
    have hm_pos : 0 < (((n - 1 : ℕ) : ℝ)) := by
      exact_mod_cast hm_nat
    have hsub_nonneg : 0 ≤ 4 * γ / ((n - 1 : ℕ) : ℝ) := by
      exact div_nonneg (mul_nonneg (by norm_num) hγ.le) hm_pos.le
    rw [han_zero]
    exact le_trans (by norm_num) (le_trans hsub_nonneg (le_max_right _ _))
  · -- Otherwise `a n > 0`, so the reciprocal branch can be evaluated at the prefix `n - 1`.
    have ha_anti := quadratic_step_recurrence_antitone hγ hstep
    have han_pos : 0 < a n := lt_of_le_of_ne (ha_nonneg n) (Ne.symm han_zero)
    have hprev_pos : 0 < a (n - 1) := by
      exact lt_of_lt_of_le han_pos (ha_anti (Nat.sub_le n 1))
    have hprefix_mono : a n ≤ a (n - 1) := ha_anti (Nat.sub_le n 1)
    have hpartition :
        halvingCount a (n - 1) + strictHalfRatioCount a (n - 1) = n - 1 :=
      halvingCount_add_strictHalfRatioCount_eq (a := a) (n - 1)
    have hcount_split :
        ((((n - 1 : ℕ) : ℝ) / 2) ≤ halvingCount a (n - 1)) ∨
          ((((n - 1 : ℕ) : ℝ) / 2) ≤ strictHalfRatioCount a (n - 1)) :=
      half_count_dichotomy_of_partition
        (h := halvingCount a (n - 1))
        (r := strictHalfRatioCount a (n - 1))
        (m := n - 1)
        hpartition
    cases hcount_split with
    | inl hhalf =>
        -- Many halving steps immediately give the geometric target.
        have hgeo_prefix :
            a (n - 1) ≤ ((1 / 2 : ℝ) ^ halvingCount a (n - 1)) * a 0 :=
          geometric_prefix_bound_of_halving_count (a := a) (γ := γ) hγ hstep (n - 1)
        have hgeo_target :
            ((1 / 2 : ℝ) ^ halvingCount a (n - 1)) * a 0 ≤
              ((1 / 2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 2)) * a 0 :=
          geometric_branch_le_target_of_halving_count (ha_nonneg 0) hhalf
        calc
          a n ≤ a (n - 1) := hprefix_mono
          _ ≤ ((1 / 2 : ℝ) ^ halvingCount a (n - 1)) * a 0 := hgeo_prefix
          _ ≤ ((1 / 2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 2)) * a 0 := hgeo_target
          _ ≤
              max (((1 / 2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 2)) * a 0)
                (4 * γ / ((n - 1 : ℕ) : ℝ)) := le_max_left _ _
    | inr hstrict =>
        -- Otherwise at least half of the steps are strict half-ratio steps, so reciprocals grow
        -- linearly and invert to the sublinear target.
        have hm : 1 ≤ n - 1 := by
          omega
        have hrecip_prefix :
            (strictHalfRatioCount a (n - 1) : ℝ) / (2 * γ) ≤
              1 / a (n - 1) - 1 / a 0 :=
          reciprocal_prefix_bound_of_strict_half_ratio_count
            (a := a) (γ := γ) hγ hstep (n - 1) hprev_pos
        have hrecip :
            (strictHalfRatioCount a (n - 1) : ℝ) / (2 * γ) ≤ 1 / a (n - 1) := by
          have hrecip0_nonneg : 0 ≤ 1 / a 0 := one_div_nonneg.mpr (ha_nonneg 0)
          linarith
        have hsub_target :
            a (n - 1) ≤ 4 * γ / ((n - 1 : ℕ) : ℝ) :=
          sublinear_branch_le_target_of_strict_half_ratio_count
            hγ hprev_pos hm hstrict hrecip
        calc
          a n ≤ a (n - 1) := hprefix_mono
          _ ≤ 4 * γ / ((n - 1 : ℕ) : ℝ) := hsub_target
          _ ≤
              max (((1 / 2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 2)) * a 0)
                (4 * γ / ((n - 1 : ℕ) : ℝ)) := le_max_right _ _

/-- A nonnegative sequence satisfying the quadratic-step recurrence is at most a positive
tolerance once the index exceeds the maximum of the logarithmic geometric threshold and the
sublinear threshold, plus one. -/
public lemma le_epsilon_of_iteration_bound
    {a : ℕ → ℝ} {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (ha_nonneg : ∀ k : ℕ, 0 ≤ a k)
    (hstep : ∀ k : ℕ, a k - a (k + 1) ≥ (1 / γ) * (a (k + 1)) ^ 2)
    {n : ℕ}
    (hn :
      max
          ((2 / Real.log 2) * (Real.log (a 0) + Real.log (1 / ε)))
          (4 * γ / ε) +
        1 ≤
        (n : ℝ)) :
    a n ≤ ε := by
  -- First extract the natural-number lower bound needed for part (1).
  have hthreshold_pos : 0 < 4 * γ / ε := by
    exact div_pos (mul_pos (by norm_num) hγ) hε
  have hone_lt_n : (1 : ℝ) < n := by
    have hmax_pos :
        0 < max
            ((2 / Real.log 2) * (Real.log (a 0) + Real.log (1 / ε)))
            (4 * γ / ε) := by
      exact lt_of_lt_of_le hthreshold_pos (le_max_right _ _)
    linarith
  have hn_nat_lt : (1 : ℕ) < n := by
    exact_mod_cast hone_lt_n
  have hn_nat : 2 ≤ n := Nat.succ_le_of_lt hn_nat_lt
  -- Apply the first part and reduce the `max` bound termwise to `ε`.
  have hmain :=
    le_max_geometric_or_sublinear hγ ha_nonneg hstep hn_nat
  have hmax_le :
      max
          ((2 / Real.log 2) * (Real.log (a 0) + Real.log (1 / ε)))
          (4 * γ / ε) ≤
        (n : ℝ) - 1 := by
    linarith
  have hgeom_threshold :
      (2 / Real.log 2) * (Real.log (a 0) + Real.log (1 / ε)) ≤
        (((n - 1 : ℕ) : ℝ)) := by
    have hgeom_to_sub : (2 / Real.log 2) * (Real.log (a 0) + Real.log (1 / ε)) ≤
        (n : ℝ) - 1 := by
      exact le_trans (le_max_left _ _) hmax_le
    have hcast_sub : (n : ℝ) - 1 = (((n - 1 : ℕ) : ℝ)) := by
      have h1 : 1 ≤ n := by omega
      rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, ← Nat.cast_sub h1]
    rw [hcast_sub] at hgeom_to_sub
    exact hgeom_to_sub
  have hsub_threshold :
      4 * γ / ε ≤ (((n - 1 : ℕ) : ℝ)) := by
    have hsub_to_sub : 4 * γ / ε ≤ (n : ℝ) - 1 := by
      exact le_trans (le_max_right _ _) hmax_le
    have hcast_sub : (n : ℝ) - 1 = (((n - 1 : ℕ) : ℝ)) := by
      have h1 : 1 ≤ n := by omega
      rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, ← Nat.cast_sub h1]
    rw [hcast_sub] at hsub_to_sub
    exact hsub_to_sub
  have hgeom_le_eps :
      ((1 / 2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 2)) * a 0 ≤ ε := by
    by_cases ha0_zero : a 0 = 0
    · simpa [ha0_zero] using (show (0 : ℝ) ≤ ε by exact hε.le)
    · have ha0_pos : 0 < a 0 := lt_of_le_of_ne (ha_nonneg 0) (Ne.symm ha0_zero)
      exact Real.geometric_term_le_epsilon_of_log_bound ha0_pos hε hgeom_threshold
  have hsub_le_eps :
      4 * γ / (((n - 1 : ℕ) : ℝ)) ≤ ε := by
    have hm_pos : 0 < (((n - 1 : ℕ) : ℝ)) := by
      have hm_nat : 1 ≤ n - 1 := by
        omega
      exact_mod_cast hm_nat
    have hmul :
        4 * γ ≤ ε * (((n - 1 : ℕ) : ℝ)) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (div_le_iff₀ hε).mp hsub_threshold
    exact (div_le_iff₀ hm_pos).mpr (by simpa [mul_comm, mul_left_comm, mul_assoc] using hmul)
  have hmax_target :
      max (((1 / 2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) / 2)) * a 0)
        (4 * γ / (((n - 1 : ℕ) : ℝ))) ≤ ε := by
    exact max_le hgeom_le_eps hsub_le_eps
  exact le_trans hmain hmax_target

/-- A positive quadratic decrease measured by the current value gives a reciprocal increment
of at least the reciprocal of the positive scale. -/
public lemma reciprocal_step_of_quadratic_decrease
    {a b : ℝ} {γ : Set.Ioi (0 : ℝ)} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a)
    (hstep : a - b ≥ (1 / (γ : ℝ)) * a ^ (2 : ℕ)) :
    1 / b - 1 / a ≥ 1 / (γ : ℝ) := by
  have hden : 0 < a * b := mul_pos ha hb
  have hrecip : 1 / b - 1 / a = (a - b) / (a * b) := by
    field_simp [ha.ne', hb.ne']
  rw [hrecip]
  have hab_nonneg : 0 ≤ a - b := sub_nonneg.mpr hba
  have hmul : a * b ≤ a ^ (2 : ℕ) := by
    simpa [pow_two] using mul_le_mul_of_nonneg_left hba ha.le
  have hdiv : (a - b) / (a ^ (2 : ℕ)) ≤ (a - b) / (a * b) := by
    exact div_le_div_of_nonneg_left hab_nonneg hden hmul
  have hsq_pos : 0 < a ^ (2 : ℕ) := by positivity
  have hstep_div : 1 / γ ≤ (a - b) / (a ^ (2 : ℕ)) := by
    rw [le_div_iff₀ hsq_pos]
    simpa [mul_assoc] using hstep
  exact le_trans hstep_div hdiv

end

end QuadraticStepRecurrence

/-- A real sequence whose decrease is at least its current square divided by a positive
scale is bounded by that scale divided by the index at every positive index. -/
public lemma sequence_le_gamma_div_of_step_difference_ge_inv_mul_sq
    {a : ℕ → ℝ} {γ : Set.Ioi (0 : ℝ)}
    (hstep : ∀ k : ℕ, a k - a (k + 1) ≥ (1 / (γ : ℝ)) * (a k) ^ (2 : ℕ))
    {k : ℕ} (hk : 1 ≤ k) :
    a k ≤ (γ : ℝ) / (k : ℝ) := by
  have hsucc : ∀ n : ℕ, a (n + 1) ≤ a n := by
    intro n
    have hsq_nonneg : 0 ≤ (1 / (γ : ℝ)) * (a n) ^ (2 : ℕ) := by
      exact mul_nonneg (one_div_nonneg.mpr γ.2.le) (sq_nonneg (a n))
    linarith [hstep n]
  have ha_anti : Antitone a := antitone_nat_of_succ_le hsucc
  have hk_nat_pos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one hk
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk_nat_pos
  have hkγ_pos : 0 < (γ : ℝ) / (k : ℝ) := div_pos γ.2 hk_pos
  by_cases hak_nonpos : a k ≤ 0
  · exact le_trans hak_nonpos hkγ_pos.le
  · have hak_pos : 0 < a k := lt_of_not_ge hak_nonpos
    have hpos : ∀ n : ℕ, n ≤ k → 0 < a n := by
      intro n hnk
      exact lt_of_lt_of_le hak_pos (ha_anti hnk)
    have hstep_recip : ∀ n : ℕ, n < k → 1 / a (n + 1) - 1 / a n ≥ 1 / (γ : ℝ) := by
      intro n hnk
      exact QuadraticStepRecurrence.reciprocal_step_of_quadratic_decrease
        (hpos n (Nat.le_of_lt hnk))
        (hpos (n + 1) (Nat.succ_le_of_lt hnk))
        (hsucc n)
        (hstep n)
    have hsum_lower :
        ∑ n ∈ Finset.range k, (1 / (γ : ℝ) : ℝ) ≤
          ∑ n ∈ Finset.range k, (1 / a (n + 1) - 1 / a n) := by
      exact Finset.sum_le_sum fun n hn ↦ hstep_recip n (Finset.mem_range.mp hn)
    have htelescoping :
        ∑ n ∈ Finset.range k, (1 / a (n + 1) - 1 / a n) = 1 / a k - 1 / a 0 := by
      simpa using (Finset.sum_range_sub (fun n ↦ (1 / a n : ℝ)) k)
    rw [htelescoping] at hsum_lower
    have hrecip_lower : (k : ℝ) * (1 / (γ : ℝ)) ≤ 1 / a k - 1 / a 0 := by
      simpa using hsum_lower
    have hrecip_nonneg : 0 ≤ 1 / a 0 := by
      exact one_div_nonneg.mpr (hpos 0 (Nat.zero_le _)).le
    have hrecip_bound : (k : ℝ) * (1 / (γ : ℝ)) ≤ 1 / a k := by
      linarith
    have htarget_recip : 1 / ((γ : ℝ) / (k : ℝ)) ≤ 1 / a k := by
      simpa [div_eq_mul_inv, one_div_div, mul_comm, mul_left_comm, mul_assoc] using hrecip_bound
    exact (one_div_le_one_div hkγ_pos hak_pos).1 htarget_recip
