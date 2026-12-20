/-
Project repository: https://github.com/optpku/ReasLib
-/

import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-! # Replacing a sharp partial sum by a weighted cutoff -/

open Finset

/-- A weight that is one below `a` and zero above `b` changes a partial sum
at any `X ∈ [a,b]` by at most the total norm on the transition interval.
The value of the weight at zero is immaterial if `f 0 = 0`. -/
theorem norm_tsum_smul_sub_sum_range_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℕ → E} {w : ℕ → ℝ} (hf : f 0 = 0)
    {a X b : ℝ} (ha : 0 ≤ a) (hx : X ∈ Set.Icc a b)
    (hl : ∀ n : ℕ, 0 < n → (n : ℝ) ≤ a → w n = 1)
    (hr : ∀ n : ℕ, b < n → w n = 0)
    (hw : ∀ n : ℕ, (n : ℝ) ∈ Set.Ioc a b → w n ∈ Set.Icc (0 : ℝ) 1) :
    ‖(∑' n : ℕ, w n • f n) - ∑ n ∈ range (⌊X⌋₊ + 1), f n‖ ≤
      ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, ‖f n‖ := by
  let g (n : ℕ) := if n ≤ ⌊X⌋₊ then f n else 0
  have he : ∑ n ∈ range (⌊X⌋₊ + 1), f n = ∑ n ∈ range (⌊b⌋₊ + 1), g n := by
    unfold g
    rw [← sum_filter]
    congr 1
    ext n
    simp only [mem_range, mem_filter, Nat.lt_succ_iff]
    exact ⟨fun hn ↦ ⟨hn.trans (Nat.floor_mono hx.2), hn⟩, And.right⟩
  rw [tsum_eq_sum (s := range (⌊b⌋₊ + 1)), he, ← sum_sub_distrib]
  · have hsub : Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ ⊆ range (⌊b⌋₊ + 1) :=
      fun _ hn ↦ mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Ioc.mp hn).2)
    rw [← sum_subset hsub]
    · refine (norm_sum_le _ _).trans (sum_le_sum ?_)
      intro n hn
      rw [Finset.mem_Ioc, Nat.floor_lt ha, Nat.le_floor_iff (ha.trans (hx.1.trans hx.2))] at hn
      have h := hw n hn
      unfold g
      split
      · rw [show w n • f n - f n = (w n - 1) • f n by rw [sub_smul, one_smul], norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h.2)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [h.1])
      · rw [sub_zero, norm_smul, Real.norm_of_nonneg h.1]
        exact mul_le_of_le_one_left (norm_nonneg _) h.2
    · intro n hn hout
      have hle := Nat.lt_succ_iff.mp (mem_range.mp hn)
      have h₁ := le_of_not_gt (fun h ↦ hout (Finset.mem_Ioc.mpr ⟨h, hle⟩))
      rw [show g n = f n from ite_eq_left (h₁.trans (Nat.floor_mono hx.1))]
      rcases Nat.eq_zero_or_pos n with rfl | hp
      · simp [hf]
      · rw [hl n hp ((Nat.le_floor_iff ha).mp h₁), one_smul, sub_self]
  · intro n hn
    rw [mem_range, Nat.lt_succ_iff, not_le,
      Nat.floor_lt (ha.trans (hx.1.trans hx.2))] at hn
    rw [hr n hn, zero_smul]

/-- Uniform version of the cutoff estimate using only the width of the
transition interval and a local bound for the summands. -/
theorem norm_tsum_smul_sub_sum_range_le_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℕ → E} {w : ℕ → ℝ} (hf : f 0 = 0)
    {a X b M : ℝ} (ha : 0 ≤ a) (hx : X ∈ Set.Icc a b)
    (hl : ∀ n : ℕ, 0 < n → (n : ℝ) ≤ a → w n = 1)
    (hr : ∀ n : ℕ, b < n → w n = 0)
    (hw : ∀ n : ℕ, (n : ℝ) ∈ Set.Ioc a b → w n ∈ Set.Icc (0 : ℝ) 1)
    (hM : 0 ≤ M) (h : ∀ n : ℕ, (n : ℝ) ∈ Set.Ioc a b → ‖f n‖ ≤ M) :
    ‖(∑' n : ℕ, w n • f n) - ∑ n ∈ range (⌊X⌋₊ + 1), f n‖ ≤ (b - a + 1) * M := by
  have hb := ha.trans (hx.1.trans hx.2)
  refine (norm_tsum_smul_sub_sum_range_le hf ha hx hl hr hw).trans ?_
  refine (sum_le_card_nsmul _ _ M fun n hn ↦ h n ?_).trans ?_
  · rwa [Finset.mem_Ioc, Nat.floor_lt ha, Nat.le_floor_iff hb] at hn
  rw [nsmul_eq_mul, Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (hx.1.trans hx.2))]
  exact mul_le_mul_of_nonneg_right (by linarith [Nat.floor_le hb, Nat.lt_floor_add_one a]) hM
