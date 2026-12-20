/-
Source: https://github.com/ShangtongZhang/rl-theory-in-lean
See LICENSES/LeanRLTheory.LICENSE for the MIT terms.
-/

/-
SPDX-License-Identifier: MIT
SPDX-FileCopyrightText: 2025 Shangtong Zhang <shangtong.zhang.cs@gmail.com>
Authors: Shangtong Zhang
-/
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Find

import ReasLib.Algebra.BigOperators.Intervals
import ReasLib.Probability.ReinforcementLearning.Defs

/-!
Robbins–Monro step sizes and anchor sequences for stochastic approximation.
-/

open Real Finset Filter

namespace StochasticApproximation

variable {α : ℕ → ℝ}

/-- The Robbins–Monro conditions for a real step-size sequence: strict positivity, divergence
of the prefix sums to infinity, and summability of the squares. -/
structure RobbinsMonro (α : ℕ → ℝ) : Prop where
  pos : ∀ n, 0 < α n
  sum : Tendsto (fun n => ∑ k ∈ range n, α k) atTop atTop
  sqsum : Summable (fun n => (α n) ^ 2)

/-- Deleting the first `k` terms of a Robbins–Monro step-size sequence preserves strict
positivity, divergence of the prefix sums, and summability of the squares. -/
def RobbinsMonro.tail (hα : RobbinsMonro α) (k : ℕ) :
    RobbinsMonro (fun n => α (n + k)) where
  pos n := hα.pos (n + k)
  sum := by
    have hshift := (tendsto_add_atTop_iff_nat k).2 hα.sum
    have htranslated := tendsto_atTop_add_const_right atTop
      (-∑ i ∈ range k, α i) hshift
    refine htranslated.congr ?_
    intro n
    change (∑ i ∈ range (n + k), α i) + (-∑ i ∈ range k, α i) =
      ∑ i ∈ range n, α (i + k)
    rw [Nat.add_comm n k, Finset.sum_range_add]
    simp_rw [Nat.add_comm k]
    abel
  sqsum := (summable_nat_add_iff k).2 hα.sqsum

/-- A Robbins–Monro step-size sequence has a nonnegative uniform upper bound. -/
lemma RobbinsMonro.bdd (hα : RobbinsMonro α) :
  ∃ C, 0 ≤ C ∧ ∀ n, α n ≤ C := by
  have := (Summable.hasSum_iff_tendsto_nat hα.sqsum).mp hα.sqsum.hasSum
  have hmono := Monotone.ge_of_tendsto ?_ this
  refine ⟨?C, ?hCnonneg, ?hC⟩
  case C => exact max 1 (∑' n, (α n) ^ 2)
  case hCnonneg => simp
  case hC =>
    intro n
    by_cases h : α n ≤ 1
    apply h.trans (by apply le_max_left)
    simp at h
    calc
      α n
    _ ≤ α n ^ 2 := by
        rw [pow_two]
        conv_lhs => rw [←mul_one (α n)]
        apply mul_le_mul_of_nonneg_left
        linarith
        linarith
    _ ≤ ∑ i ∈ range (n + 1), α i ^ 2 := by
      apply single_le_sum (a := n)
      intro i hi
      positivity
      simp
    _ ≤ ∑' i, α i ^ 2 := by
      apply hmono
    _ ≤ max 1 (∑' n, (α n) ^ 2) := by
      apply le_max_right
  intro n m hnm
  simp
  apply sum_le_sum_of_subset_of_nonneg
  simp [hnm]
  intro i _ _
  positivity

/-- Thresholds `T` satisfying the Robbins–Monro conditions, paired with an antitone base
step-size sequence `α` satisfying the same conditions. -/
structure Anchors where
  hα : RobbinsMonro α
  hα_mono : Antitone α
  T : ℕ → ℝ
  hT : RobbinsMonro T

section anchors

variable {anc : Anchors (α := α)}

/-- The threshold `anc.T m` is reached by the sum of the step sizes on `[tm, k)`. -/
def Anchors.le (m tm : ℕ) :=
  fun k => anc.T m ≤ ∑ i ∈ Ico tm k, α i

/-- Decide whether the sum of the step sizes on `[tm, k)` reaches the threshold `anc.T m`. -/
noncomputable def Anchors.decidableLe (anc : Anchors (α := α)) (m tm : ℕ) :
    DecidablePred (anc.le m tm) := by
  intro k
  simp [Anchors.le]
  by_cases h : anc.T m ≤ ∑ i ∈ Ico tm k, α i
  case pos => exact isTrue h
  case neg => exact isFalse h

/-- For any threshold index `m` and starting index `tm`, some endpoint `k` gives a block
`[tm, k)` whose step sizes sum to at least `anc.T m`. -/
lemma Anchors.exists_le :
  ∀ m tm, ∃ k, anc.le m tm k := by
  intro m tm
  simp [le]
  have := (tendsto_add_atTop_iff_nat tm).mpr anc.hα.sum
  have := exists_le_of_tendsto_atTop this 0 (anc.T m + ∑ i ∈ range tm, α i)
  obtain ⟨k, ⟨_, hk⟩⟩ := this
  simp_rw [range_eq_Ico] at hk
  nth_rw 2 [←Ico_union_Ico_eq_Ico (b := tm)] at hk
  rw [sum_union, add_comm] at hk
  simp at hk
  use (k + tm)
  apply Ico_disjoint_Ico_consecutive
  simp
  simp

/-- The anchor boundaries start at zero. The next boundary is the first index at which
the block starting at the current boundary reaches the current threshold. -/
noncomputable def Anchors.t : ℕ → ℕ
| 0 => 0
| n + 1 =>
  let P := anc.le n (t n)
  let hP := anc.exists_le n (t n)
  @Nat.find P (anc.decidableLe n (t n)) hP

/-- The successor boundary is given by the least-index search for threshold attainment. -/
lemma Anchors.t_def : ∀ n, anc.t (n + 1) =
  @Nat.find (anc.le n (anc.t n)) (anc.decidableLe n (anc.t n))
    (anc.exists_le n (anc.t n)) :=
  by intro n; rfl

/-- The next anchor boundary is the least endpoint whose block sum reaches the current
threshold. -/
lemma Anchors.isLeast_t_succ (anc : Anchors (α := α)) (n : ℕ) :
    IsLeast {k : ℕ | anc.le n (anc.t n) k} (anc.t (n + 1)) := by
  rw [anc.t_def n]
  refine ⟨@Nat.find_spec _ (anc.decidableLe n (anc.t n)) (anc.exists_le n (anc.t n)), ?_⟩
  intro k hk
  exact @Nat.find_min' _ (anc.decidableLe n (anc.t n)) (anc.exists_le n (anc.t n)) k hk

/-- The first anchor boundary is zero. -/
lemma Anchors.t_init : anc.t 0 = 0 := rfl

/-- Every anchor boundary is strictly smaller than its successor. -/
lemma Anchors.t_mono : ∀ n, anc.t n < anc.t (n + 1) := by
    intro n
    simp [t, le]
    intro m hm
    rw [Ico_eq_empty_iff.mpr]
    simp
    exact anc.hT.pos n
    simp
    exact hm

/-- The sequence of anchor boundaries is strictly increasing. -/
lemma Anchors.t_mono' : StrictMono anc.t := by
  intro n
  have : ∀ m, n ≤ m → n ≠ m → anc.t n < anc.t m := by
    apply Nat.le_induction
    simp
    intro m hm hnm _
    by_cases h : n = m
    rw [←h]
    apply t_mono
    have := hnm h
    have := anc.t_mono m
    linarith
  intro m hnm
  apply this m hnm.le hnm.ne

/-- The block step size is the sum of the base step sizes between consecutive anchor boundaries. -/
noncomputable def Anchors.β : ℕ → ℝ :=
  fun n => ∑ i ∈ Finset.Ico (anc.t n) (anc.t (n + 1)), α i

/-- The block step size at `n` is the sum on the half-open interval `[anc.t n, anc.t (n + 1))`. -/
lemma Anchors.β_def : ∀ n,
  anc.β n = ∑ i ∈ Ico (anc.t n) (anc.t (n + 1)), α i := by
  intro n
  rfl

/-- Each block step size is at least its threshold. -/
lemma Anchors.T_le_β :
  ∀ n, anc.T n ≤ anc.β n := by
  intro n
  simp [β]
  have := @Nat.find_spec (anc.le n (anc.t n)) (anc.decidableLe n (anc.t n))
    (anc.exists_le n (anc.t n))
  simp [le] at this
  exact this

/-- A block step size exceeds its threshold by at most the last base step size in the block. -/
lemma Anchors.β_le_T_add_α :
  ∀ n, anc.β n ≤ anc.T n + α (anc.t (n + 1) - 1) := by
  intro n
  have := anc.t_mono n
  simp [Anchors.β]
  have := (@Nat.le_find_iff (anc.le n (anc.t n)) (anc.decidableLe n (anc.t n))
    (anc.exists_le n (anc.t n)) (anc.t (n + 1))).mp
    (anc.t_def n).le (anc.t (n + 1) - 1) ?_
  simp [Anchors.le] at this
  rw [←Ico_union_Ico_eq_Ico (b := anc.t (n + 1) - 1), sum_union]
  grw [this]
  rw [Nat.Ico_pred_singleton]
  simp
  omega
  apply Ico_disjoint_Ico_consecutive
  omega
  simp
  omega

/-- The sum of the first `m` thresholds is bounded above by the sum of the base step sizes
with indices below `anc.t m`. -/
lemma Anchors.sum_T_le_sum_α :
  ∀ m, ∑ k ∈ range m, anc.T k ≤ ∑ k ∈ range (anc.t m), α k := by
  intro m
  induction m
  case zero =>
    simp
    apply sum_nonneg
    intro i hi
    exact (anc.hα.pos i).le
  case succ m ih =>
    simp_rw [range_eq_Ico] at *
    rw [←Ico_union_Ico_eq_Ico (b := m), sum_union]
    conv_rhs =>
      rw [←Ico_union_Ico_eq_Ico (b := t m) (by simp) ((anc.t_mono m).le)]
    rw [sum_union]
    grw [ih]
    simp
    exact T_le_β m
    apply Ico_disjoint_Ico_consecutive
    apply Ico_disjoint_Ico_consecutive
    simp
    simp

/-- The block step sizes are positive, their prefix sums diverge to infinity, and their
squares are summable. -/
lemma Anchors.robbinsMonro_of_β : RobbinsMonro anc.β := by
  have hpos : ∀ n, 0 < anc.β n := by
    intro n
    simp [β]
    apply sum_pos
    intro i hi
    exact anc.hα.pos i
    simp
    apply t_mono
  constructor
  case pos => exact hpos
  case sum =>
    simp [β]
    apply Tendsto.congr
    intro n
    rw [range_eq_Ico, Finset.sum_Ico_sum_Ico, anc.t_init]
    simp
    exact anc.t_mono'.monotone
    simpa only [Function.comp_def, range_eq_Ico] using
      anc.hα.sum.comp (anc.t_mono'.tendsto_atTop)
  case sqsum =>
    apply Summable.of_nonneg_of_le
    intro n; positivity
    intro n
    grw [β_le_T_add_α, add_sq_le]
    exact (hpos n).le
    apply Summable.mul_left
    apply Summable.add
    exact anc.hT.sqsum
    let f := fun n => anc.t (n + 1) - 1
    have : Function.Injective f := by
      intro x y hxy
      simp [f] at hxy
      have : anc.t (x + 1) = anc.t (y + 1) := by
        have := anc.t_mono x
        have := anc.t_mono y
        omega
      have := anc.t_mono'.injective this
      simp at this
      exact this
    have := anc.hα.sqsum.comp_injective this
    apply Summable.congr this
    intro n
    simp [f]

/-- The anchors are sufficiently sparse if a single nonnegative constant times the square
of each block step size bounds the base step size at that block's starting boundary. -/
noncomputable def SufficientlySparse (anc : Anchors (α := α)) : Prop :=
  ∃ C, 0 ≤ C ∧ ∀ n, α (anc.t n) ≤ C * anc.β n ^ 2

end anchors

/-- The shifted inverse-power function `x ↦ (x + n₀)^(-ν)` on the reals. -/
noncomputable def inv_poly (ν : ℝ) (n₀ : ℕ) : ℝ → ℝ :=
  fun n => (n + n₀) ^ (-ν)

/-- The natural-index samples of the shifted inverse-power function satisfy the Robbins–Monro
conditions when `1 / 2 < ν ≤ 1` and the offset `n₀` is positive. -/
lemma robbinsMonro_of_inv_poly
  {ν : ℝ} (hν : 1 / 2 < ν ∧ ν ≤ 1) {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
  RobbinsMonro fun n => inv_poly ν n₀ n := by
  constructor
  case pos =>
    intro n
    simp [inv_poly]
    positivity
  case sum =>
    simp [inv_poly]
    have := tendsto_sum_range_one_div_nat_succ_atTop
    have := (tendsto_add_atTop_iff_nat (n₀ - 1)).mpr this
    have := tendsto_atTop_add_const_right atTop
      (-∑ i ∈ range (n₀ - 1), 1 / ((i + 1) : ℝ)) this
    simp_rw [range_eq_Ico, ←sub_eq_add_neg] at this
    have h₁ : 0 ≤ n₀ - 1 := by linarith
    have h₂ : ∀ n, n₀ - 1 ≤ n + (n₀ - 1) := by intro n; linarith
    conv at this =>
      congr; ext n
      rw [←Ico_union_Ico_eq_Ico (b := n₀ - 1), sum_union, add_sub_cancel_left]
      rw [sum_Ico_eq_sum_range]
      simp
      rfl
      apply Ico_disjoint_Ico_consecutive
      exact h₁
      apply h₂
    apply tendsto_atTop_mono ?_ this
    intro n
    apply sum_le_sum
    intro k hk
    simp [Nat.cast_sub hn₀.ge]
    ring_nf
    rw [rpow_neg]
    apply (inv_le_inv₀ ?_ ?_).mpr
    grw [hν.2]
    simp
    rw [←add_zero 1]
    apply add_le_add
    exact_mod_cast hn₀
    simp
    positivity
    positivity
    positivity
  case sqsum =>
    simp [inv_poly]
    apply Summable.congr
    case hfg =>
      intro n
      rw [←rpow_mul_natCast]
      positivity
    have := summable_nat_rpow (p := -ν * (2 : ℕ)).mpr (by simp; linarith)
    obtain ⟨C, hC⟩ := this
    let C' := ∑ i ∈ range n₀, (i : ℝ) ^ (-ν * (2 : ℕ))
    rw [←sub_add_cancel (a := C)
      (b := C')] at hC
    have hC' := (hasSum_nat_add_iff n₀).mpr hC
    simp at *
    refine ⟨C - C', hC'⟩

set_option maxHeartbeats 400000 in
/-- For `2 / 3 < ν < 1`, the natural-index step sizes `(n + 2)^(-ν)` admit sufficiently
sparse anchors. -/
lemma anchors_of_inv_poly {ν : ℝ} (hν : ν ∈ Set.Ioo (2 / 3) 1) :
  ∃ anc : Anchors (α := fun n => inv_poly ν 2 n), SufficientlySparse anc:= by
  set α := fun n : ℕ => inv_poly ν 2 n
  simp at hν
  have : 2 - ν ≠ 0 := by linarith
  have : 0 < (1 - ν)⁻¹ := by apply inv_pos_of_pos; linarith

  set zmin : ℝ := 1 / 2
  set zmax := ν / (2 - ν)
  have : zmax < 1 := by
    simp [zmax]
    apply (div_lt_one₀ ?_).mpr
    linarith
    linarith
  set z := 2⁻¹ * (zmin + zmax)
  have : zmin < zmax := by
    simp [zmin, zmax]
    ring_nf
    apply (lt_mul_inv_iff₀ ?_).mpr
    linarith
    linarith
  have hz : zmin < z ∧ z < zmax := by
    constructor
    case left =>
      simp [z]
      ring_nf
      apply lt_add_of_sub_left_lt
      simp [←mul_one_sub]
      ring_nf
      simp [this]
    case right =>
      simp [z]
      ring_nf
      apply add_lt_of_lt_sub_right
      rw [←mul_one_sub]
      ring_nf
      simp [this]
  have hzν : (1 - z) * -((1 - ν)⁻¹ * ν) ≤ -(z * 2) := by
    simp
    rw [sub_mul]
    apply le_add_of_sub_left_le
    ring_nf
    apply sub_left_le_of_le_add
    rw [←sub_eq_add_neg]
    apply le_sub_left_of_add_le
    rw [mul_assoc, ←mul_add]
    grw [hz.2.le]
    simp [zmax]
    apply le_of_eq
    rw [div_mul_eq_mul_div₀, mul_div_assoc]
    simp
    apply Or.inl
    apply div_eq_of_eq_mul
    linarith
    apply mul_right_cancel₀ (b := 1 - ν)
    linarith
    rw [add_mul, mul_assoc, inv_mul_cancel₀, mul_comm (b := 2 - ν),
      mul_assoc, inv_mul_cancel₀]
    ring_nf
    linarith
    linarith
    apply add_nonneg; apply mul_nonneg; linarith; linarith; simp
  have : 0 < (-ν + 1) / (-z + 1) := by
    apply div_pos
    linarith
    linarith
  have hnrpow : ∀ n, 1 ≤ n → 0 < ((n : ℝ) + 1) ^ (1 - z) - 1 := by
    intro n hn
    simp
    apply one_lt_rpow
    simp
    linarith
    linarith
  set η := 1 - (2 : ℝ) ^ (z - 1)
  have : 0 < η := by
    simp [η]
    have : z - 1 < 0 := by linarith
    have := (rpow_lt_rpow_left_iff (x := 2) (by simp)).mpr this
    simp at this
    exact this
  have hη : ∀ n, 1 ≤ n → ((n : ℝ) + 1) ^ (1 - z) - 1 ≥ η * (n + 1) ^ (1 - z)
    := by
    intro n hn
    simp
    apply le_sub_right_of_add_le
    apply add_le_of_le_sub_left
    simp [←one_sub_mul, η]
    nth_rw 1 [←rpow_zero 2]
    have : 0 = z - 1 + (1 - z) := by ring
    rw [this, rpow_add]
    apply mul_le_mul_of_nonneg_left
    have : 2 ≤ n + 1 := by linarith
    grw [this]
    linarith
    positivity
    simp
  set T := fun n : ℕ => inv_poly z 1 n
  set anc : Anchors (α := α) := by
    constructor
    case T => exact T
    case hα =>
      apply robbinsMonro_of_inv_poly
      constructor; linarith; linarith
      simp
    case hα_mono =>
      intro x y hxy
      simp [α, inv_poly]
      apply Real.rpow_le_rpow_of_nonpos
      linarith
      simp [hxy]
      linarith
    case hT =>
      apply robbinsMonro_of_inv_poly
      constructor; exact hz.1; linarith
      rfl
  have : ∃ C, 0 ≤ C ∧ ∀ (n : ℕ), α (anc.t n) ≤ C * anc.T n ^ 2 := by
    set C₁ :=
      ((-ν + 1) / (-z + 1)) ^ (-((-ν + 1)⁻¹ * ν)) * η ^ (-((-ν + 1)⁻¹ * ν))
    refine ⟨?C, ?hCnonneg, ?hC⟩
    case C => exact max C₁ (α 0 / T 0 ^ 2)
    case hCnonneg =>
      apply LE.le.trans ?_ (by apply le_max_right)
      simp [α, inv_poly, T]
      positivity
    case hC =>
      intro n
      by_cases hn : n = 0
      case pos =>
        simp [hn, Anchors.t, anc]
        rw [max_mul_of_nonneg, div_mul_cancel₀]
        simp
        simp [T]
        simp [inv_poly]
        positivity
      have hn : 1 ≤ n := by omega
      have := hnrpow n (by simp; linarith)
      have hineq := anc.sum_T_le_sum_α n
      simp [α] at hineq
      set f := fun n => inv_poly ν 2 (n - 1)
      have hf : AntitoneOn f (Set.Icc 0 (0 + ↑(anc.t n))) := by
        intro x hx y hy hxy
        simp [f, inv_poly]
        ring_nf
        apply Real.rpow_le_rpow_of_nonpos
        simp at hx; linarith
        linarith
        linarith
      have := AntitoneOn.sum_le_integral hf
      simp [f] at this
      conv_rhs at this =>
        simp [inv_poly]
      rw [intervalIntegral.integral_comp_add_right (f := fun x => x ^ (-ν)),
        integral_rpow] at this
      have hineq := hineq.trans this
      simp [anc, T] at hineq
      set f := fun n : ℝ => inv_poly z 1 n
      have hf : AntitoneOn f (Set.Icc 0 (0 + ↑n)) := by
        intro x hx y hy hxy
        simp [f]
        apply Real.rpow_le_rpow_of_nonpos
        simp at hx; simp; linarith
        linarith
        have := hz.1
        simp [zmin] at this
        linarith
      have := AntitoneOn.integral_le_sum hf
      simp [f, inv_poly] at this
      rw [intervalIntegral.integral_comp_add_right (f := fun x => x ^ (-z)),
        integral_rpow] at this
      simp at this
      simp [inv_poly] at hineq
      have hineq := this.trans hineq
      have this : -1 + 2 = (1 : ℝ) := by ring
      simp [this] at hineq
      have hineq := (le_div_iff₀ (by linarith)).mp hineq
      have hineq := hineq.trans (sub_le_self _ (by linarith))
      have hineq := (Real.rpow_inv_le_iff_of_pos ?_ (by linarith) (by linarith)).mpr hineq
      have : (anc.t n : ℝ) - 1 + 2 ≤ (anc.t n : ℝ) + 2 := by linarith
      simp only [inv_poly, anc, T] at this
      have hineq := (hineq.trans_eq (by simp)).trans this
      have hineq := Real.rpow_le_rpow_of_nonpos (z := -ν) ?_ hineq (by linarith)
      simp [α, inv_poly, anc, T]
      apply LE.le.trans
      apply le_of_eq_of_le (by simp <;> rfl) hineq
      rw [←Real.rpow_mul, ←Real.rpow_mul_natCast, div_mul_eq_mul_div,
        mul_div_assoc, mul_rpow]
      simp
      rw [mul_comm, max_mul_of_nonneg]
      apply LE.le.trans ?_ (by apply le_max_left)
      simp [C₁]
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left
      simp_rw [neg_add_eq_sub]
      have := hη n (by simp; linarith)
      have := Real.rpow_le_rpow_of_nonpos (z := -((1 - ν)⁻¹ * ν)) ?_ this
        (neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr (by linarith)) (by linarith)))
      grw [this]
      rw [mul_rpow]
      apply mul_le_mul_of_nonneg_left
      rw [←Real.rpow_mul]
      apply (rpow_le_rpow_left_iff ?_).mpr
      exact hzν
      simp; linarith
      positivity
      positivity
      positivity
      positivity
      positivity
      positivity
      positivity
      rw [neg_add_eq_sub]; positivity
      apply div_nonneg; linarith; linarith
      linarith
      simp_rw [neg_add_eq_sub]
      apply mul_nonneg; apply div_nonneg; linarith; linarith; linarith
      apply rpow_pos_of_pos
      simp_rw [neg_add_eq_sub]
      apply mul_pos; apply div_pos; linarith; linarith; linarith
      simp_rw [neg_add_eq_sub]
      apply mul_nonneg; apply div_nonneg; linarith; linarith; linarith
      simp; apply Or.inl; linarith
      simp; apply Or.inl; linarith
  use anc
  obtain ⟨C, hCnonneg, hC⟩ := this
  refine ⟨C, hCnonneg, ?hC⟩
  intro n
  grw [hC]
  grw [anc.T_le_β]
  simp [anc, T, inv_poly]
  positivity

end StochasticApproximation
