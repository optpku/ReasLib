/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang, Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long, Zaiwen Wen, ReasBook
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import ReasLib.Analysis.Convex.IntervalIntegral
public import ReasLib.MeasureTheory.Integral.Improper

/-!
# Comparisons between sums and integrals

Monotonicity bounds finite sums of integer samples by interval integrals.
Convexity gives an upper bound using intervals centered at the sample
points. For positive powers, integrating the power function gives a lower
bound for the corresponding finite sum.

For a nonnegative decreasing function integrable on compact subintervals
of a half-line, the sampled series converges exactly when the improper
integral does. In the convergent case the sample sum exceeds the integral
by at most the initial sample. An upper bound on the partial sums
of coefficients suffices for the corresponding weighted integral test.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapters 8 and 13.
* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Chapter 6.
* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 7.
* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Section 5.5.
-/

@[expose] public section

open scoped Interval

/-- For integers `a ≤ b`, the sum of integer samples of a continuous antitone real function
on `[a - 1, b + 1]` lies between its integrals over `[a, b + 1]` and `[a - 1, b]`. -/
theorem sum_integer_samples_bounds_intervalIntegrals_of_antitoneOn
    (f : ℝ → ℝ) (a b : ℤ) (hab : a ≤ b)
    (h_cont : ContinuousOn f (Set.Icc (((a - 1 : ℤ) : ℝ)) (((b + 1 : ℤ) : ℝ))))
    (h_anti : AntitoneOn f (Set.Icc (((a - 1 : ℤ) : ℝ)) (((b + 1 : ℤ) : ℝ)))) :
    ((∫ t in (a : ℝ)..(((b + 1 : ℤ) : ℝ)), f t) ≤
      Finset.sum (Finset.Icc a b) (fun k ↦ f (k : ℝ))) ∧
      (Finset.sum (Finset.Icc a b) (fun k ↦ f (k : ℝ)) ≤
        ∫ t in (((a - 1 : ℤ) : ℝ))..(b : ℝ), f t) := by
  have _ := h_cont
  let n : ℕ := (b + 1 - a).toNat
  have h_nonneg : 0 ≤ b + 1 - a := by
    linarith
  have h_right : a + n = b + 1 := by
    dsimp [n]
    rw [← Int.toNat_of_nonneg h_nonneg]
    omega
  have h_left : a - 1 + n = b := by
    dsimp [n]
    rw [← Int.toNat_of_nonneg h_nonneg]
    omega
  have h_end_right : (a : ℝ) + n = ((b + 1 : ℤ) : ℝ) := by
    exact_mod_cast h_right
  have h_end_left : (((a - 1 : ℤ) : ℝ)) + n = (b : ℝ) := by
    exact_mod_cast h_left
  -- Reindex the integer sum to the `Finset.range n` shape expected by mathlib's comparison API.
  have h_sum_eq :
      Finset.sum (Finset.Icc a b) (fun k ↦ f (k : ℝ)) =
        Finset.sum (Finset.range n) (fun i ↦ f ((a + i : ℤ) : ℝ)) := by
    dsimp [n]
    rw [Int.Icc_eq_finset_map]
    rw [Finset.sum_map]
    rfl
  -- Restrict antitonicity to the two shifted integration intervals.
  have h_left_window : AntitoneOn f (Set.Icc (a : ℝ) (((b + 1 : ℤ) : ℝ))) := by
    refine h_anti.mono ?_
    intro x hx
    refine ⟨?_, hx.2⟩
    exact le_trans (by norm_num) hx.1
  have h_right_window : AntitoneOn f (Set.Icc (((a - 1 : ℤ) : ℝ)) (b : ℝ)) := by
    refine h_anti.mono ?_
    intro x hx
    refine ⟨hx.1, ?_⟩
    exact le_trans hx.2 (by norm_num)
  have h_left_window' : AntitoneOn f (Set.Icc (a : ℝ) ((a : ℝ) + n)) := by
    rw [h_end_right]
    exact h_left_window
  have h_right_window' :
      AntitoneOn f (Set.Icc (((a - 1 : ℤ) : ℝ)) ((((a - 1 : ℤ) : ℝ)) + n)) := by
    rw [h_end_left]
    exact h_right_window
  constructor
  · -- On `[a, b + 1]`, the integral is bounded above by the sum of the left endpoint samples.
    calc
      (∫ t in (a : ℝ)..(((b + 1 : ℤ) : ℝ)), f t)
          = ∫ t in (a : ℝ)..((a : ℝ) + n), f t := by rw [h_end_right]
      _ ≤ Finset.sum (Finset.range n) (fun i ↦ f ((a : ℝ) + i)) := by
        exact h_left_window'.integral_le_sum
      _ = Finset.sum (Finset.range n) (fun i ↦ f ((a + i : ℤ) : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp
      _ = Finset.sum (Finset.Icc a b) (fun k ↦ f (k : ℝ)) := h_sum_eq.symm
  · -- On `[a - 1, b]`, the same comparison with right endpoints yields the reverse bound.
    calc
      Finset.sum (Finset.Icc a b) (fun k ↦ f (k : ℝ))
          = Finset.sum (Finset.range n) (fun i ↦ f ((a + i : ℤ) : ℝ)) := h_sum_eq
      _ = Finset.sum (Finset.range n) (fun i ↦ f ((((a - 1 : ℤ) : ℝ)) + (i + 1 : ℕ))) := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [add_assoc, add_left_comm, add_comm, sub_eq_add_neg]
      _ ≤ ∫ t in (((a - 1 : ℤ) : ℝ))..((((a - 1 : ℤ) : ℝ)) + n), f t := by
        exact h_right_window'.sum_le_integral
      _ = ∫ t in (((a - 1 : ℤ) : ℝ))..(b : ℝ), f t := by rw [h_end_left]

/-- For a positive real exponent, the sum of natural-number powers over `Ico K (n + 1)`
dominates the integral of the power function from `K` to `n`. -/
public lemma rpow_sum_Ico_lower_bound
    {δ : ℝ} (hδ : 0 < δ) {K n : ℕ} (hKn : K ≤ n) :
    (((n : ℝ) ^ (1 + δ) - (K : ℝ) ^ (1 + δ)) / (1 + δ)) ≤
      Finset.sum (Finset.Ico K (n + 1)) (fun k ↦ (k : ℝ) ^ δ) := by
  have hδ_nonneg : 0 ≤ δ := le_of_lt hδ
  have hIntegral :
      ∫ x in (K : ℝ)..(n : ℝ), x ^ δ =
        (((n : ℝ) ^ (1 + δ) - (K : ℝ) ^ (1 + δ)) / (1 + δ)) := by
    rw [_root_.integral_rpow (a := (K : ℝ)) (b := (n : ℝ)) (r := δ) (by left; linarith)]
    ring_nf
  have hIntervalBound :
      ∀ k ∈ Finset.Ico K n,
        ∫ x in (k : ℝ)..(((k + 1 : ℕ) : ℝ)), x ^ δ ≤ (((k + 1 : ℕ) : ℝ) ^ δ) := by
    intro k hk
    have hk_le : (k : ℝ) ≤ (((k + 1 : ℕ) : ℝ)) := by exact_mod_cast Nat.le_succ k
    have hδ_gt_neg_one : -1 < δ := by
      linarith
    have hfk :
        IntervalIntegrable (fun x : ℝ ↦ x ^ δ) MeasureTheory.volume (k : ℝ) (((k + 1 : ℕ) : ℝ)) := by
      exact intervalIntegral.intervalIntegrable_rpow' (a := (k : ℝ))
        (b := (((k + 1 : ℕ) : ℝ))) hδ_gt_neg_one
    have hgk :
        IntervalIntegrable (fun _ : ℝ ↦ (((k + 1 : ℕ) : ℝ) ^ δ)) MeasureTheory.volume
          (k : ℝ) (((k + 1 : ℕ) : ℝ)) := by
      exact continuous_const.intervalIntegrable _ _
    have hmono :
        ∀ x ∈ Set.Icc (k : ℝ) (((k + 1 : ℕ) : ℝ)), x ^ δ ≤ (((k + 1 : ℕ) : ℝ) ^ δ) := by
      intro x hx
      have hx_nonneg : 0 ≤ x := le_trans (Nat.cast_nonneg k) hx.1
      exact
        (Real.monotoneOn_rpow_Ici_of_exponent_nonneg hδ_nonneg)
          (show x ∈ Set.Ici (0 : ℝ) from hx_nonneg)
          (show (((k + 1 : ℕ) : ℝ)) ∈ Set.Ici (0 : ℝ) from by
            show 0 ≤ (((k + 1 : ℕ) : ℝ))
            positivity)
          hx.2
    calc
      ∫ x in (k : ℝ)..(((k + 1 : ℕ) : ℝ)), x ^ δ ≤
          ∫ x in (k : ℝ)..(((k + 1 : ℕ) : ℝ)), (((k + 1 : ℕ) : ℝ) ^ δ) :=
        intervalIntegral.integral_mono_on hk_le hfk hgk hmono
      _ = (((k + 1 : ℕ) : ℝ) ^ δ) := by
        simp [intervalIntegral.integral_const]
  have hPartitionLe :
      ∫ x in (K : ℝ)..(n : ℝ), x ^ δ ≤
        Finset.sum (Finset.Ico K n) (fun k ↦ (((k + 1 : ℕ) : ℝ) ^ δ)) := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico
      (f := fun x : ℝ ↦ x ^ δ) (μ := MeasureTheory.volume) hKn]
    · exact Finset.sum_le_sum hIntervalBound
    · intro k hk
      have hδ_gt_neg_one : -1 < δ := by
        linarith
      exact intervalIntegral.intervalIntegrable_rpow' (a := (k : ℝ))
        (b := (((k + 1 : ℕ) : ℝ))) hδ_gt_neg_one
  have hShift :
      Finset.sum (Finset.Ico K n) (fun k ↦ (((k + 1 : ℕ) : ℝ) ^ δ)) =
        Finset.sum (Finset.Ico (K + 1) (n + 1)) (fun k ↦ (k : ℝ) ^ δ) := by
    rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
    simp [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  have hInsert :
      Finset.sum (Finset.Ico (K + 1) (n + 1)) (fun k ↦ (k : ℝ) ^ δ) ≤
        Finset.sum (Finset.Ico K (n + 1)) (fun k ↦ (k : ℝ) ^ δ) := by
    have hKterm_nonneg : 0 ≤ (K : ℝ) ^ δ := Real.rpow_nonneg (Nat.cast_nonneg K) δ
    rw [Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hKn) (fun k ↦ (k : ℝ) ^ δ)]
    simpa [add_comm] using (le_add_of_nonneg_left hKterm_nonneg :
      Finset.sum (Finset.Ico (K + 1) (n + 1)) (fun k ↦ (k : ℝ) ^ δ) ≤
        (K : ℝ) ^ δ +
          Finset.sum (Finset.Ico (K + 1) (n + 1)) (fun k ↦ (k : ℝ) ^ δ))
  calc
    (((n : ℝ) ^ (1 + δ) - (K : ℝ) ^ (1 + δ)) / (1 + δ)) =
        ∫ x in (K : ℝ)..(n : ℝ), x ^ δ := by
          rw [hIntegral]
    _ ≤ Finset.sum (Finset.Ico K n) (fun k ↦ (((k + 1 : ℕ) : ℝ) ^ δ)) := hPartitionLe
    _ = Finset.sum (Finset.Ico (K + 1) (n + 1)) (fun k ↦ (k : ℝ) ^ δ) := hShift
    _ ≤ Finset.sum (Finset.Ico K (n + 1)) (fun k ↦ (k : ℝ) ^ δ) := hInsert


namespace Real

open Filter MeasureTheory
open scoped Topology BigOperators

/-- For `p > 0`, the sum of the `p`th powers from `1` through `m` lies between
`m ^ (p + 1) / (p + 1)` and that integral approximation plus `m ^ p`. -/
theorem sum_range_succ_rpow_bounds {p : ℝ} (hp : 0 < p) (m : ℕ) :
    (m : ℝ) ^ (p + 1) / (p + 1) ≤ ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ p ∧
    (∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ p) ≤
      (m : ℝ) ^ (p + 1) / (p + 1) + (m : ℝ) ^ p := by
  have hmono : MonotoneOn (fun x : ℝ ↦ x ^ p) (Set.Icc 0 (0 + (m : ℝ))) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow hx.1 hxy hp.le
  have hInt : ∫ x in (0 : ℝ)..m, x ^ p = (m : ℝ) ^ (p + 1) / (p + 1) := by
    rw [integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith : p + 1 ≠ 0), sub_zero]
  have hlo := hmono.integral_le_sum
  have hhi := hmono.sum_le_integral
  simp only [zero_add, Nat.cast_add, Nat.cast_one] at hlo hhi
  rw [hInt] at hlo hhi
  refine ⟨hlo, ?_⟩
  have hshift : (∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ p) =
      (∑ k ∈ Finset.range m, (k : ℝ) ^ p) + (m : ℝ) ^ p := by
    simpa [Real.zero_rpow hp.ne', Nat.cast_add, Nat.cast_one] using
      (Finset.sum_range_succ' (f := fun k : ℕ ↦ (k : ℝ) ^ p) m).symm.trans
        (Finset.sum_range_succ (fun k : ℕ ↦ (k : ℝ) ^ p) m)
  rw [hshift]
  linarith

/-- For `p > 0`, the sum of the `p`th powers from `1` through `m`, divided by
`m ^ (p + 1)`, tends to `1 / (p + 1)`. For positive `m`, the normalized excess is at most `1 / m`. -/
theorem tendsto_sum_range_succ_rpow_div {p : ℝ} (hp : 0 < p) :
    Tendsto (fun m : ℕ ↦ (∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ p) /
      (m : ℝ) ^ (p + 1)) atTop (𝓝 (1 / (p + 1))) := by
  have hInv : Tendsto (fun m : ℕ ↦ 1 / (m : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_nhds_zero_nat
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun _ : ℕ ↦ 1 / (p + 1))
    (h := fun m : ℕ ↦ 1 / (p + 1) + 1 / (m : ℝ)) tendsto_const_nhds
    (by simpa using tendsto_const_nhds.add hInv)
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
    have h := div_le_div_of_nonneg_right (sum_range_succ_rpow_bounds hp m).1
      (Real.rpow_nonneg hmreal.le (p + 1))
    have heq : ((m : ℝ) ^ (p + 1) / (p + 1)) / (m : ℝ) ^ (p + 1) = 1 / (p + 1) := by
      field_simp
    rwa [heq] at h
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
    have h := div_le_div_of_nonneg_right (sum_range_succ_rpow_bounds hp m).2
      (Real.rpow_nonneg hmreal.le (p + 1))
    have heq : (m : ℝ) ^ p / (m : ℝ) ^ (p + 1) = 1 / (m : ℝ) := by
      rw [Real.rpow_add_one hmreal.ne' p]
      field_simp
    have heq' : ((m : ℝ) ^ (p + 1) / (p + 1)) / (m : ℝ) ^ (p + 1) = 1 / (p + 1) := by
      field_simp
    rwa [add_div, heq', heq] at h

/-- For `p > 0`, the sum of the `p`th powers from `1` through `m` is
asymptotically equivalent to `m ^ (p + 1) / (p + 1)` as `m` tends to infinity. -/
theorem sum_range_succ_rpow_isEquivalent {p : ℝ} (hp : 0 < p) :
    Asymptotics.IsEquivalent atTop (fun m : ℕ ↦ ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ p)
      (fun m ↦ (m : ℝ) ^ (p + 1) / (p + 1)) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have ht : Tendsto (fun m : ℕ ↦
      ((∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ p) / (m : ℝ) ^ (p + 1)) * (p + 1))
      atTop (𝓝 1) := by
    simpa only [one_div_mul_cancel (by linarith : p + 1 ≠ 0)] using
      (tendsto_sum_range_succ_rpow_div hp).mul_const (p + 1)
  convert ht using 1
  funext m
  dsimp
  rw [div_div_eq_mul_div]
  ring

end Real

open MeasureTheory


/-- An antitone nonnegative weight preserves inequalities between partial sums. -/
theorem Finset.sum_range_mul_le_of_sum_range_le
    {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {a b w : ℕ → R} (h : ∀ n : ℕ, ∑ i ∈ range n, a i ≤ ∑ i ∈ range n, b i)
    (hw : Antitone w) (hn : 0 ≤ w) (n : ℕ) :
    ∑ i ∈ range n, a i * w i ≤ ∑ i ∈ range n, b i * w i := by
  let d i := a i - b i
  have hd (m : ℕ) : ∑ i ∈ range m, d i ≤ 0 := by
    simpa only [d, sum_sub_distrib, sub_nonpos] using h m
  suffices h' : ∑ i ∈ range n, d i * w i ≤ (∑ i ∈ range n, d i) * w n by
    simpa only [d, sub_mul, sum_sub_distrib, sub_nonpos] using
      h'.trans (mul_nonpos_of_nonpos_of_nonneg (hd n) (hn n))
  induction n with
  | zero => simp
  | succ n ih =>
    refine le_trans ?_ (mul_le_mul_of_nonpos_left (hw (Nat.le_succ n)) (hd (n + 1)))
    rw [sum_range_succ, sum_range_succ, add_mul]
    exact add_le_add_left ih _

namespace AntitoneOn

open MeasureTheory

/-- A partial-sum bound controls a weighted series by the integral test,
even for a weight singular at zero. The initial term uses a separate bound. -/
theorem summable_mul_of_sum_range_le {φ : ℝ → ℝ} {a : ℕ → ℝ} {C : ℝ}
    (hφ : AntitoneOn φ (Set.Ioi 0)) (hi : IntegrableOn φ (Set.Ioi 0))
    (hφ₀ : ∀ x, 0 ≤ x → 0 ≤ φ x)
    (ha : 0 ≤ a) (h : ∀ n : ℕ, ∑ i ∈ Finset.range n, a i ≤ C * n) :
    Summable (fun n : ℕ ↦ a n * φ n) ∧
      ∑' n : ℕ, a n * φ n ≤ C * (max (φ 0) (φ 1) + ∫ t in Set.Ioi 0, φ t) := by
  have hC : 0 ≤ C := (ha 0).trans (by simpa using h 1)
  have hnn : ∀ n : ℕ, 0 ≤ a n * φ n :=
    fun n ↦ mul_nonneg (ha n) (hφ₀ _ (Nat.cast_nonneg _))
  let w (n : ℕ) := if n = 0 then max (φ 0) (φ 1) else φ n
  have hw0 : 0 ≤ w := by
    intro n
    by_cases hn : n = 0
    · simp only [w, ite_eq_left hn]
      exact le_max_of_le_left (hφ₀ 0 le_rfl)
    · simpa [w, hn] using hφ₀ n (Nat.cast_nonneg _)
  have hw : Antitone w := by
    intro i j hij
    by_cases hj : j = 0
    · simp [Nat.eq_zero_of_le_zero (hij.trans_eq hj), hj]
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
    by_cases hi : i = 0
    · simp only [w, ite_eq_right hj, ite_eq_left hi]
      exact (hφ (by simp) (by simp [Nat.pos_of_ne_zero hj]) hj').trans (le_max_right _ _)
    · simp only [w, ite_eq_right hj, ite_eq_right hi]
      exact hφ (by simp [Nat.pos_of_ne_zero hi]) (by simp [Nat.pos_of_ne_zero hj])
        (by exact_mod_cast hij)
  have hc (n : ℕ) : ∑ i ∈ Finset.range n, a i ≤ ∑ _i ∈ Finset.range n, C := by
    simpa [mul_comm] using h n
  have hb (n : ℕ) : ∑ i ∈ Finset.range n, a i * φ i ≤
      C * (max (φ 0) (φ 1) + ∫ t in Set.Ioi 0, φ t) := by
    refine (Finset.sum_le_sum ?_).trans
      ((Finset.sum_range_mul_le_of_sum_range_le hc hw hw0 n).trans ?_)
    · intro i _
      apply mul_le_mul_of_nonneg_left _ (ha i)
      by_cases hz : i = 0 <;> simp [w, hz]
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hC
    cases n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact add_nonneg (le_max_of_le_left (hφ₀ 0 le_rfl))
        (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ hφ₀ _ ht.le)
    | succ n =>
      rw [Finset.sum_range_succ', add_comm]
      simp only [w, Nat.succ_ne_zero, ↓reduceIte]
      apply add_le_add_right
      have h1 : AntitoneOn φ (Set.Ioc 0 (0 + n)) := hφ.mono Set.Ioc_subset_Ioi_self
      have h2 : IntegrableOn φ (Set.Icc 0 (0 + n)) :=
        by rw [integrableOn_Icc_iff_integrableOn_Ioc]; exact hi.mono_set Set.Ioc_subset_Ioi_self
      have hn := h1.sum_le_integral_of_integrableOn h2
      simp only [zero_add] at hn
      refine hn.trans ?_
      rw [intervalIntegral.integral_of_le (Nat.cast_nonneg _)]
      exact setIntegral_mono_set hi
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ hφ₀ _ hx.le)
        (Set.Ioc_subset_Ioi_self.eventuallyLE)
  exact ⟨summable_of_sum_range_le hnn hb, Real.tsum_le_of_sum_range_le hnn hb⟩


/-- A nonnegative antitone zero-based sampled tail differs from its
improper integral by at most the zeroth sample. -/
lemma tsum_sub_integral_Ioi_zero_bounds {φ : ℝ → ℝ}
    (hanti : AntitoneOn φ (Set.Ici (0 : ℝ)))
    (hint : IntegrableOn φ (Set.Ioi (0 : ℝ)))
    (hnonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ φ t) :
    0 ≤ (∑' n : ℕ, φ n) - ∫ t in Set.Ioi (0 : ℝ), φ t ∧
      ((∑' n : ℕ, φ n) - ∫ t in Set.Ioi (0 : ℝ), φ t ≤ φ 0) := by
  have hnonnegIoi : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ φ t := fun t ht ↦
    hnonneg t (by simpa [Set.mem_Ici] using ht.le)
  have hsummable : Summable (fun n : ℕ ↦ φ n) :=
    hanti.summable_of_integrableOn_Ioi_zero hint hnonnegIoi
  constructor
  · -- The integral-test lower bound gives the nonnegative side of the sandwich.
    exact sub_nonneg.mpr (hanti.integral_le_tsum hsummable hnonnegIoi)
  · -- The converse integral-test bound controls the excess by the first sample.
    have hupper := hanti.tsum_le_integral hint hnonnegIoi
    linarith

end AntitoneOn

namespace Finset

/-- The difference between the shifted and unshifted `range m`
partial sums telescopes to the endpoint defect. -/
private lemma sumRangeShift_sub_sumRange_eq {α : Type*} [AddCommGroup α] (f : ℕ → α) :
    ∀ m : ℕ, (∑ k ∈ Finset.range m, f (k + 1)) - ∑ k ∈ Finset.range m, f k = f m - f 0
  | 0 => by
      -- The empty prefix has no interior contribution, so only the endpoints remain.
      simp
  | m + 1 => by
      -- Extend the two range sums by one term, then telescope the interior defect inductively.
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      calc
        (∑ k ∈ Finset.range m, f (k + 1)) + f (m + 1) - ((∑ k ∈ Finset.range m, f k) + f m)
            = ((∑ k ∈ Finset.range m, f (k + 1)) - ∑ k ∈ Finset.range m, f k) +
                (f (m + 1) - f m) := by
                  simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
        _ = (f m - f 0) + (f (m + 1) - f m) := by rw [sumRangeShift_sub_sumRange_eq]
        _ = f (m + 1) - f 0 := by abel_nf

end Finset

/-- The nat-valued cell count `(b + 1 - a).toNat` lands at the real
endpoint `b + 1`. -/
-- Proof idea: use `hab` to remove the `Int.toNat`, recast the resulting integer identity to `ℝ`,
-- and then normalize the endpoint arithmetic.
private lemma int_shifted_endpoint_cast (a b : ℤ) (hab : a ≤ b) :
    (a : ℝ) + (b + 1 - a).toNat = (b : ℝ) + 1 := by
  have hN_nonneg : 0 ≤ b + 1 - a := by linarith
  have hN_cast : ((b + 1 - a).toNat : ℤ) = b + 1 - a := by
    simp [Int.toNat_of_nonneg hN_nonneg]
  have hN_real : ((b + 1 - a).toNat : ℝ) = (b : ℝ) + 1 - a := by
    exact_mod_cast hN_cast
  linarith

/-- After centering the unit cells, the shifted nat-valued cell count lands
at the right endpoint `b + 1 / 2`. -/
-- Proof idea: subtract `1 / 2` from the endpoint identity proved in
-- `int_shifted_endpoint_cast`.
private lemma int_shifted_centered_endpoint_cast (a b : ℤ) (hab : a ≤ b) :
    (a : ℝ) - (1 / 2 : ℝ) + (b + 1 - a).toNat = (b : ℝ) + (1 / 2 : ℝ) := by
  have hendpoint := int_shifted_endpoint_cast a b hab
  linarith

/-- Rewrite the integer sample sum over `Finset.Icc a b` as a shifted sum
over `Finset.range ((b + 1 - a).toNat)`. -/
-- Proof idea: expand `Int.Icc_eq_finset_map` and simplify the cast of each translated integer
-- sample.
private lemma sum_Icc_int_cast_eq_sum_range_shift (ξ : ℝ → ℝ) (a b : ℤ) :
    (∑ k ∈ Finset.Icc a b, ξ (k : ℝ)) =
      ∑ i ∈ Finset.range ((b + 1 - a).toNat), ξ ((a : ℝ) + i) := by
  rw [Int.Icc_eq_finset_map, Finset.sum_map]
  refine Finset.sum_congr rfl ?_
  intro i hi
  norm_num [Int.cast_add, add_comm, add_left_comm, add_assoc]

/-- Each shifted integer sample is bounded by the integral over its
centered unit cell. -/
-- Proof idea: restrict the global convexity hypothesis to the centered cell indexed by `i`, then
-- apply the midpoint-versus-cell-average estimate on that cell.
private lemma centered_sample_le_centered_cell_integral (ξ : ℝ → ℝ) (a b : ℤ) (hab : a ≤ b)
    (hconvex :
      ConvexOn ℝ (Set.Icc ((a : ℝ) - (1 / 2 : ℝ)) ((b : ℝ) + (1 / 2 : ℝ))) ξ)
    {i : ℕ} (hi : i < (b + 1 - a).toNat) :
    ξ ((a : ℝ) + i) ≤
      ∫ x in ((a : ℝ) - (1 / 2 : ℝ) + i)..(((a : ℝ) - (1 / 2 : ℝ)) + (i + 1)), ξ x := by
  let m : ℝ := (a : ℝ) + i
  have hi_nonneg : 0 ≤ (i : ℝ) := by positivity
  have hi_succ_le : (i : ℝ) + 1 ≤ (b + 1 - a).toNat := by
    exact_mod_cast Nat.succ_le_of_lt hi
  have hright : m + (1 / 2 : ℝ) ≤ (b : ℝ) + (1 / 2 : ℝ) := by
    have hendpoint := int_shifted_centered_endpoint_cast a b hab
    dsimp [m]
    linarith
  have hsubset :
      Set.Icc (m - (1 / 2 : ℝ)) (m + (1 / 2 : ℝ)) ⊆
        Set.Icc ((a : ℝ) - (1 / 2 : ℝ)) ((b : ℝ) + (1 / 2 : ℝ)) := by
    intro x hx
    constructor
    · -- The shifted cell starts no earlier than the global centered interval.
      have hleft : (a : ℝ) - (1 / 2 : ℝ) ≤ m - (1 / 2 : ℝ) := by
        dsimp [m]
        nlinarith
      exact hleft.trans hx.1
    · -- The shifted cell ends before the global centered interval endpoint because `i + 1 ≤ N`.
      exact hx.2.trans hright
  have hcell :
      ConvexOn ℝ (Set.Icc (m - (1 / 2 : ℝ)) (m + (1 / 2 : ℝ))) ξ :=
    hconvex.subset hsubset (convex_Icc _ _)
  -- The centered cell midpoint estimate becomes the shifted-cell integral after rewriting
  -- the endpoints around `m = a + i`.
  have hm_left : (a : ℝ) - (1 / 2 : ℝ) + i = m - (1 / 2 : ℝ) := by
    dsimp [m]
    ring
  have hm_right : (a : ℝ) - (1 / 2 : ℝ) + (i + 1) = m + (1 / 2 : ℝ) := by
    dsimp [m]
    ring
  rw [hm_left, hm_right]
  exact ConvexOn.midpoint_le_integral_centeredUnitInterval (ξ := ξ) (m := m) hcell

/-- The sum of centered unit-cell integrals collapses to the full centered
interval integral. -/
-- Proof idea: each summand integrates over an adjacent unit interval, so the canonical adjacent
-- interval decomposition theorem collapses the range sum to one integral.
private lemma sum_centered_cell_integrals_eq_intervalIntegral (ξ : ℝ → ℝ) (a b : ℤ) (hab : a ≤ b)
    (hconvex :
      ConvexOn ℝ (Set.Icc ((a : ℝ) - (1 / 2 : ℝ)) ((b : ℝ) + (1 / 2 : ℝ))) ξ) :
    ∑ i ∈ Finset.range ((b + 1 - a).toNat),
      ∫ x in ((a : ℝ) - (1 / 2 : ℝ) + i)..(((a : ℝ) - (1 / 2 : ℝ)) + (i + 1)), ξ x
      =
    ∫ x in ((a : ℝ) - (1 / 2 : ℝ))..((b : ℝ) + (1 / 2 : ℝ)), ξ x := by
  let c : ℕ → ℝ := fun i ↦ ((a : ℝ) - (1 / 2 : ℝ)) + i
  have hint :
      ∀ k < (b + 1 - a).toNat, IntervalIntegrable ξ volume (c k) (c (k + 1)) := by
    intro k hk
    let m : ℝ := (a : ℝ) + k
    have hk_nonneg : 0 ≤ (k : ℝ) := by positivity
    have hk_succ_le : (k : ℝ) + 1 ≤ (b + 1 - a).toNat := by
      exact_mod_cast Nat.succ_le_of_lt hk
    have hright : m + (1 / 2 : ℝ) ≤ (b : ℝ) + (1 / 2 : ℝ) := by
      have hendpoint := int_shifted_centered_endpoint_cast a b hab
      dsimp [m]
      linarith
    have hsubset :
        Set.Icc (m - (1 / 2 : ℝ)) (m + (1 / 2 : ℝ)) ⊆
          Set.Icc ((a : ℝ) - (1 / 2 : ℝ)) ((b : ℝ) + (1 / 2 : ℝ)) := by
      intro x hx
      constructor
      · -- The `k`-th centered cell starts inside the global centered interval.
        have hleft : (a : ℝ) - (1 / 2 : ℝ) ≤ m - (1 / 2 : ℝ) := by
          dsimp [m]
          nlinarith
        exact hleft.trans hx.1
      · -- The `k`-th centered cell ends inside the global centered interval because `k + 1 ≤ N`.
        exact hx.2.trans hright
    have hcell :
        ConvexOn ℝ (Set.Icc (m - (1 / 2 : ℝ)) (m + (1 / 2 : ℝ))) ξ :=
      hconvex.subset hsubset (convex_Icc _ _)
    -- Each adjacent summand is exactly one centered unit cell once `m = a + k` is expanded.
    have hk_left : c k = m - (1 / 2 : ℝ) := by
      dsimp [c, m]
      ring
    have hk_right : c (k + 1) = m + (1 / 2 : ℝ) := by
      calc
        c (k + 1) = (a : ℝ) - (1 / 2 : ℝ) + k + 1 := by
          simp [c, add_assoc, add_left_comm, add_comm]
        _ = (a : ℝ) + k + (1 / 2 : ℝ) := by ring
        _ = m + (1 / 2 : ℝ) := by simp [m, add_assoc]
    rw [hk_left, hk_right]
    exact ConvexOn.intervalIntegrable_centeredUnitInterval (ξ := ξ) (m := m) hcell
  have hcN : c ((b + 1 - a).toNat) = (b : ℝ) + (1 / 2 : ℝ) := by
    dsimp [c]
    simpa using int_shifted_centered_endpoint_cast a b hab
  have hc0 : c 0 = (a : ℝ) - (1 / 2 : ℝ) := by
    simp [c]
  -- The range sum is a chain of adjacent unit-cell integrals, so the canonical collapse theorem
  -- reduces it to the single centered interval integral.
  have hsum :=
    intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := ξ) (a := c) hint
  rw [hc0, hcN] at hsum
  simpa [c] using hsum

/-- If a real function is decreasing on `[a, b + 1]` and convex on
`[a - 1 / 2, b + 1 / 2]`, then the sum of its integer samples from `a` to `b` lies between the
integral over `[a, b + 1]` and the centered integral over `[a - 1 / 2, b + 1 / 2]`. -/
-- Proof sketch: the lower bound comes from applying monotonicity on each unit interval
-- `[k, k + 1]`, while the upper bound comes from convexity on each centered interval
-- `[k - 1 / 2, k + 1 / 2]` and summing the resulting midpoint estimates.
theorem sum_int_Icc_mem_Icc_integrals_of_antitoneOn_convexOn
    (ξ : ℝ → ℝ) (a b : ℤ) (hab : a ≤ b)
    (hantitone : AntitoneOn ξ (Set.Icc (a : ℝ) ((b : ℝ) + 1)))
    (hconvex :
      ConvexOn ℝ (Set.Icc ((a : ℝ) - (1 / 2 : ℝ)) ((b : ℝ) + (1 / 2 : ℝ))) ξ) :
    (∑ k ∈ Finset.Icc a b, ξ (k : ℝ)) ∈
      Set.Icc
        (∫ x in (a : ℝ)..((b : ℝ) + 1), ξ x)
        (∫ x in ((a : ℝ) - (1 / 2 : ℝ))..((b : ℝ) + (1 / 2 : ℝ)), ξ x) := by
  let N : ℕ := (b + 1 - a).toNat
  let sampleSum : ℝ := ∑ k ∈ Finset.Icc a b, ξ (k : ℝ)

  -- The nat-valued cell count reaches the right endpoint.
  have shifted_endpoint_cast : (a : ℝ) + N = (b : ℝ) + 1 := by
    simpa [N] using int_shifted_endpoint_cast a b hab

  -- Rewrite the integer-indexed sample sum as a shifted `Finset.range`.
  have sum_Icc_int_cast_eq_sum_range_shift :
      sampleSum = ∑ i ∈ Finset.range N, ξ ((a : ℝ) + i) := by
    simpa [sampleSum, N] using
      sum_Icc_int_cast_eq_sum_range_shift (ξ := ξ) (a := a) (b := b)

  rw [Set.mem_Icc]
  constructor
  · -- The lower bound follows directly from the canonical antitone sum-integral comparison.
    have hanti_shifted : AntitoneOn ξ (Set.Icc (a : ℝ) ((a : ℝ) + N)) := by
      simpa [shifted_endpoint_cast] using hantitone
    calc
      ∫ x in (a : ℝ)..((b : ℝ) + 1), ξ x
          = ∫ x in (a : ℝ)..((a : ℝ) + N), ξ x := by rw [shifted_endpoint_cast]
      _ ≤ ∑ i ∈ Finset.range N, ξ ((a : ℝ) + i) := hanti_shifted.integral_le_sum
      _ = sampleSum := sum_Icc_int_cast_eq_sum_range_shift.symm
  · -- Apply the convex midpoint estimate on each centered cell and join the adjacent integrals.
    have upper_bound :
        sampleSum ≤
          ∫ x in ((a : ℝ) - (1 / 2 : ℝ))..((b : ℝ) + (1 / 2 : ℝ)), ξ x := by
      rw [sum_Icc_int_cast_eq_sum_range_shift]
      -- Each centered unit cell dominates its midpoint sample, so summing the cellwise
      -- inequalities reduces the upper bound to a chain of adjacent interval integrals.
      calc
        ∑ i ∈ Finset.range N, ξ ((a : ℝ) + i)
            ≤ ∑ i ∈ Finset.range N,
                ∫ x in ((a : ℝ) - (1 / 2 : ℝ) + i)..(((a : ℝ) - (1 / 2 : ℝ)) + (i + 1)), ξ x := by
                  refine Finset.sum_le_sum ?_
                  intro i hi
                  exact centered_sample_le_centered_cell_integral
                    (ξ := ξ) (a := a) (b := b) hab hconvex (Finset.mem_range.1 hi)
        _ = ∫ x in ((a : ℝ) - (1 / 2 : ℝ))..((b : ℝ) + (1 / 2 : ℝ)), ξ x := by
              exact sum_centered_cell_integrals_eq_intervalIntegral
                (ξ := ξ) (a := a) (b := b) hab hconvex
    simpa [sampleSum] using upper_bound

end

public section

open Set Filter Real
open scoped BigOperators

/-- If `f : [k, ∞) → ℝ` is
nonnegative and decreasing for some integer `k`, then the series
`∑_{n = k}^{∞} f n` converges if and only if the improper integral `∫ k^∞ f`
converges. In the convergent case,
`∫ k^∞ f ≤ ∑_{n = k}^{∞} f n ≤ f k + ∫ k^∞ f`. -/
theorem AntitoneOn.improperIntegral_test {f : ℝ → ℝ} {k : ℕ}
    (hmono : AntitoneOn f (Set.Ici (k : ℝ)))
    (hpos : ∀ x, (k : ℝ) ≤ x → 0 ≤ f x)
    (hInt : ∀ c, MeasureTheory.IntegrableOn f (Set.Icc (k : ℝ) c)) :
    (Summable (fun n : ℕ => f (n + k)) ↔ ImproperIntegral.AtTopConverges f k) ∧
      (∀ {l}, ImproperIntegral.AtTop f k l →
        Summable (fun n : ℕ => f (n + k)) →
          l ≤ tsum (fun n : ℕ => f (n + k)) ∧
            tsum (fun n : ℕ => f (n + k)) ≤ f k + l) := by
  let seq : ℕ → ℝ := fun n => f ((k : ℝ) + n)
  let S : ℕ → ℝ := fun n => Finset.sum (Finset.range n) seq
  let A : ℕ → ℝ := fun n => (∫ x in (k : ℝ)..((k : ℝ) + n), f x)

  have hseq_eq : (fun n : ℕ => f (n + k)) = seq := by
    funext n
    simp [seq, add_comm]

  have hseq_nonneg : ∀ n, 0 ≤ seq n := by
    intro n
    have hk : (k : ℝ) ≤ (k : ℝ) + n := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.zero_le n)
      linarith
    simpa [seq] using hpos ((k : ℝ) + n) hk

  have hA_mono : Monotone A := by
    intro m n hmn
    have hkm : (k : ℝ) ≤ (k : ℝ) + m := by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.zero_le m)
      linarith
    have hmn' : (k : ℝ) + m ≤ (k : ℝ) + n := by
      simpa [add_comm, add_left_comm, add_assoc] using
        (add_le_add_left (Nat.cast_le.mpr hmn) (k : ℝ))
    exact intervalIntegral.mono_upper_of_nonneg (f := f) (a := (k : ℝ))
      (hInt := hInt) (hpos := hpos) hkm hmn'

  have hmono_Icc : ∀ n : ℕ, AntitoneOn f (Set.Icc (k : ℝ) ((k : ℝ) + n)) := by
    intro n
    exact hmono.mono (by
      intro x hx
      exact hx.1)

  have hA_le_S : ∀ n, A n ≤ S n := by
    intro n
    simpa [A, S, seq, add_assoc, add_left_comm, add_comm] using
      (AntitoneOn.integral_le_sum (f := f) (x₀ := (k : ℝ)) (a := n) (hf := hmono_Icc n))

  have hshift_le_A : ∀ n, Finset.sum (Finset.range n) (fun i => seq (i + 1)) ≤ A n := by
    intro n
    simpa [A, seq, add_assoc, add_left_comm, add_comm] using
      (AntitoneOn.sum_le_integral (f := f) (x₀ := (k : ℝ)) (a := n) (hf := hmono_Icc n))

  have hS_le_fk_add_A : ∀ n, S n ≤ seq 0 + A n := by
    intro n
    cases n with
    | zero =>
        have h0 : 0 ≤ seq 0 := hseq_nonneg 0
        simpa [S, A] using h0
    | succ n =>
        have hA_step : A n ≤ A (n + 1) := hA_mono (Nat.le_succ n)
        calc
          S (n + 1) = seq 0 + Finset.sum (Finset.range n) (fun i => seq (i + 1)) := by
            calc
              S (n + 1) = Finset.sum (Finset.range (n + 1)) seq := by simp [S]
              _ = Finset.sum (Finset.range n) (fun i => seq (i + 1)) + seq 0 := by
                simpa using (Finset.sum_range_succ' (f := seq) n)
              _ = seq 0 + Finset.sum (Finset.range n) (fun i => seq (i + 1)) := by ring
          _ ≤ seq 0 + A n := by
            gcongr
            exact hshift_le_A n
          _ ≤ seq 0 + A (n + 1) := by
            gcongr

  have hS_step : ∀ n, S n ≤ S (n + 1) := by
    intro n
    calc
      S n ≤ S n + seq n := by
        linarith [hseq_nonneg n]
      _ = S (n + 1) := by
        simp [S, Finset.sum_range_succ, add_comm]

  have hS_mono : Monotone S := monotone_nat_of_le_succ hS_step

  have hsum_le_tsum : ∀ {hs : Summable seq} n, S n ≤ tsum seq := by
    intro hs n
    refine Summable.sum_le_tsum (s := Finset.range n) ?_ hs
    intro i hi
    exact hseq_nonneg i

  refine ⟨?_, ?_⟩
  · constructor
    · intro hs0
      have hs : Summable seq := by
        simpa [hseq_eq] using hs0
      let g : ℝ → ℝ := fun t => ∫ x in (k : ℝ)..max t (k : ℝ), f x
      let T : ℝ := tsum seq
      have hg_mono : Monotone g :=
        intervalIntegral.monotone_integral_max (f := f) (a := (k : ℝ)) hInt hpos
      have hg_le : ∀ t, g t ≤ T := by
        intro t
        let n : ℕ := Nat.ceil (max t (k : ℝ) - k)
        have hmaxk : (k : ℝ) ≤ max t (k : ℝ) := le_max_right t (k : ℝ)
        have hmaxn : max t (k : ℝ) ≤ (k : ℝ) + n := by
          have hceil : max t (k : ℝ) - k ≤ (n : ℝ) := Nat.le_ceil (max t (k : ℝ) - k)
          linarith
        have h1 :
            g t ≤ ∫ x in (k : ℝ)..((k : ℝ) + n), f x := by
          simpa [g] using
            (intervalIntegral.mono_upper_of_nonneg (f := f) (a := (k : ℝ))
              (hInt := hInt) (hpos := hpos) (s := max t (k : ℝ)) (t := (k : ℝ) + n)
              hmaxk hmaxn)
        have h2 : ∫ x in (k : ℝ)..((k : ℝ) + n), f x ≤ S n := hA_le_S n
        exact h1.trans (h2.trans (hsum_le_tsum (hs := hs) n))
      have hgbdd : BddAbove (Set.range g) := by
        refine ⟨T, ?_⟩
        intro y hy
        rcases hy with ⟨t, rfl⟩
        exact hg_le t
      have hg_tend : Tendsto g atTop (nhds (⨆ t : ℝ, g t)) :=
        tendsto_atTop_ciSup hg_mono hgbdd
      have hEq :
          (fun c : ℝ => ∫ x in (k : ℝ)..c, f x) =ᶠ[atTop] g := by
        refine eventuallyEq_of_mem (Ioi_mem_atTop (k : ℝ)) ?_
        intro c hc
        have hck : (k : ℝ) ≤ c := le_of_lt hc
        simp [g, max_eq_left hck]
      have hTend :
          Tendsto (fun c : ℝ => ∫ x in (k : ℝ)..c, f x) atTop (nhds (⨆ t : ℝ, g t)) :=
        hg_tend.congr' hEq.symm
      exact ⟨⨆ t : ℝ, g t, ⟨hInt, hTend⟩⟩
    · intro hconv
      rcases hconv with ⟨l, hl⟩
      have hNat :
          Tendsto (fun n : ℕ => (k : ℝ) + n) atTop atTop := by
        have hNatCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop
        simpa [add_assoc, add_left_comm, add_comm] using
          (Filter.tendsto_atTop_add_const_left (l := atTop) (C := (k : ℝ)) hNatCast)
      have hA_tend : Tendsto A atTop (nhds l) := by
        simpa only [A, Function.comp_def] using (hl.2.comp hNat)
      have hA_event : ∀ᶠ n : ℕ in atTop, A n ≤ l + 1 := by
        refine (hA_tend.eventually (gt_mem_nhds (lt_add_of_pos_right l zero_lt_one))).mono ?_
        intro n hn
        exact hn.le
      rcases (Filter.eventually_atTop.mp hA_event) with ⟨N, hN⟩
      let c : ℝ := max (S N) (seq 0 + (l + 1))
      have hbound_sum : ∀ n, S n ≤ c := by
        intro n
        by_cases hn : n ≤ N
        · exact (hS_mono hn).trans (le_max_left _ _)
        · have hNn : N ≤ n := Nat.le_of_lt (lt_of_not_ge hn)
          have hA_n : A n ≤ l + 1 := hN n hNn
          have hS_n : S n ≤ seq 0 + A n := hS_le_fk_add_A n
          have hS_n' : S n ≤ seq 0 + (l + 1) := by
            exact hS_n.trans (by gcongr)
          exact hS_n'.trans (le_max_right _ _)
      have hs : Summable seq := by
        refine summable_of_sum_range_le (f := seq) (c := c) hseq_nonneg ?_
        intro n
        simpa [S, c] using hbound_sum n
      simpa [hseq_eq] using hs
  · intro l hl hs0
    have hs : Summable seq := by
      simpa [hseq_eq] using hs0
    let T : ℝ := tsum seq
    have hNat : Tendsto (fun n : ℕ => (k : ℝ) + n) atTop atTop := by
      have hNatCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop
      simpa [add_assoc, add_left_comm, add_comm] using
        (Filter.tendsto_atTop_add_const_left (l := atTop) (C := (k : ℝ)) hNatCast)
    have hA_tend : Tendsto A atTop (nhds l) := by
      simpa only [A, Function.comp_def] using (hl.2.comp hNat)
    have hS_tend : Tendsto S atTop (nhds T) := by
      simpa [S, T] using hs.hasSum.tendsto_sum_nat
    have hleft : l ≤ T := by
      refine tendsto_le_of_eventuallyLE hA_tend hS_tend ?_
      exact Filter.Eventually.of_forall hA_le_S
    have hright : T ≤ seq 0 + l := by
      have hSeqA_tend : Tendsto (fun n : ℕ => seq 0 + A n) atTop (nhds (seq 0 + l)) :=
        tendsto_const_nhds.add hA_tend
      refine tendsto_le_of_eventuallyLE hS_tend hSeqA_tend ?_
      exact Filter.Eventually.of_forall hS_le_fk_add_A
    refine ⟨?_, ?_⟩
    · simpa [T, hseq_eq] using hleft
    · simpa [T, seq, hseq_eq, add_assoc, add_left_comm, add_comm] using hright

end
