/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic.NormNum

/-!
# A jump discontinuity at zero

`Real.jumpDiscontinuity` is minus one on negative inputs and one
on nonnegative inputs. Its values along sequences approaching zero
from the left and right have distinct limits. Along the sequence
`(-1)^n / (n + 1)`, the function values alternate and diverge.
These sequences exhibit the failure of continuity at zero.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Chapter 3, Section 3.2.
-/

public section

open Filter
open scoped Topology Rat

namespace Real

/-- The real jump function has value −1 on negative arguments and value 1 on nonnegative arguments. -/
noncomputable def jumpDiscontinuity (x : ℝ) : ℝ :=
  if x < 0 then -1 else 1

/-- The jump function has value −1 at every negative real number. -/
lemma jumpDiscontinuity_of_neg {x : ℝ} (hx : x < 0) :
    jumpDiscontinuity x = -1 := by
  unfold jumpDiscontinuity
  simp [hx]

/-- The jump function has value 1 at every nonnegative real number. -/
lemma jumpDiscontinuity_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    jumpDiscontinuity x = 1 := by
  unfold jumpDiscontinuity
  have hx' : ¬ x < 0 := not_lt_of_ge hx
  simp [hx']

/-- The jump function along negative reciprocal successor integers tends to −1. -/
lemma jumpDiscontinuity_left_sequence :
    Tendsto (fun n : ℕ => jumpDiscontinuity (-((n.succ : ℝ)⁻¹)))
      atTop (𝓝 (-1 : ℝ)) := by
  classical
  have hconst :
      (fun n : ℕ => jumpDiscontinuity (-((n.succ : ℝ)⁻¹))) =
        fun _ : ℕ => (-1 : ℝ) := by
    funext n
    have hxpos :
        0 < (n.succ : ℝ)⁻¹ :=
      inv_pos.2 (by exact_mod_cast Nat.succ_pos n)
    have hxneg :
        -((n.succ : ℝ)⁻¹) < 0 := by
      simpa using mul_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hxpos
    exact jumpDiscontinuity_of_neg hxneg
  have hlimit :
      Tendsto (fun _ : ℕ => (-1 : ℝ)) atTop (𝓝 (-1 : ℝ)) :=
    tendsto_const_nhds
  exact hconst ▸ hlimit

/-- The jump function along positive reciprocal successor integers tends to 1. -/
lemma jumpDiscontinuity_right_sequence :
    Tendsto (fun n : ℕ => jumpDiscontinuity ((n.succ : ℝ)⁻¹))
      atTop (𝓝 (1 : ℝ)) := by
  classical
  have hconst :
      (fun n : ℕ => jumpDiscontinuity ((n.succ : ℝ)⁻¹)) =
        fun _ : ℕ => (1 : ℝ) := by
    funext n
    have hxpos :
        0 < (n.succ : ℝ)⁻¹ :=
      inv_pos.2 (by exact_mod_cast Nat.succ_pos n)
    exact jumpDiscontinuity_of_nonneg hxpos.le
  have hlimit :
      Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (1 : ℝ)) :=
    tendsto_const_nhds
  exact hconst ▸ hlimit

/-- The jump function along the alternating reciprocal successor sequence has no real limit. -/
lemma jumpDiscontinuity_alternating_sequence_diverges :
    ¬ ∃ l : ℝ,
      Tendsto (fun n : ℕ =>
        jumpDiscontinuity (((-1 : ℝ) ^ n) / (n.succ : ℝ))) atTop (𝓝 l) := by
  classical
  intro h
  rcases h with ⟨l, hlim⟩
  have h_even_index :
      Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
    refine Filter.tendsto_atTop.2 ?_
    intro N
    refine Filter.eventually_atTop.2 ?_
    refine ⟨N, ?_⟩
    intro n hn
    have hle : n ≤ 2 * n := by
      convert (Nat.le_add_right n n) using 1
      simp [two_mul]
    exact le_trans hn hle
  have h_odd_index :
      Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop := by
    refine Filter.tendsto_atTop.2 ?_
    intro N
    refine Filter.eventually_atTop.2 ?_
    refine ⟨N, ?_⟩
    intro n hn
    have hle : n ≤ 2 * n := by
      convert (Nat.le_add_right n n) using 1
      simp [two_mul]
    have hsucc : 2 * n ≤ 2 * n + 1 := Nat.le_succ _
    exact le_trans hn (le_trans hle hsucc)
  have h_even_values :
      ∀ n : ℕ,
        jumpDiscontinuity (((-1 : ℝ) ^ (2 * n)) / ((2 * n).succ : ℝ)) = 1 := by
    intro n
    have h_even := (even_two_mul n).neg_one_pow (α := ℝ)
    have hden_pos :
        0 < ((2 * n).succ : ℝ) := by
      exact_mod_cast Nat.succ_pos (2 * n)
    have hxpos :
        0 < ((-1 : ℝ) ^ (2 * n)) / ((2 * n).succ : ℝ) := by
      have : 0 < ((2 * n).succ : ℝ)⁻¹ := inv_pos.mpr hden_pos
      simpa [h_even, div_eq_mul_inv] using this
    exact jumpDiscontinuity_of_nonneg hxpos.le
  have h_odd_values :
      ∀ n : ℕ,
        jumpDiscontinuity (((-1 : ℝ) ^ (2 * n + 1)) /
            ((2 * n + 1).succ : ℝ)) = -1 := by
    intro n
    have h_odd := (show Odd (2 * n + 1) from ⟨n, rfl⟩).neg_one_pow (α := ℝ)
    have hden_pos :
        0 < ((2 * n + 1).succ : ℝ) := by
      exact_mod_cast Nat.succ_pos (2 * n + 1)
    have hxneg :
        ((-1 : ℝ) ^ (2 * n + 1)) / ((2 * n + 1).succ : ℝ) < 0 := by
      have hden_inv :
          0 < ((2 * n + 1).succ : ℝ)⁻¹ :=
        inv_pos.mpr hden_pos
      have hnum_neg :
          (-1 : ℝ) ^ (2 * n + 1) < 0 := by
        simp [h_odd]
      have hxneg' :
          ((-1 : ℝ) ^ (2 * n + 1)) * ((2 * n + 1).succ : ℝ)⁻¹ < 0 :=
        mul_neg_of_neg_of_pos hnum_neg hden_inv
      simpa [div_eq_mul_inv] using hxneg'
    exact jumpDiscontinuity_of_neg hxneg
  have h_even_const :
      (fun n : ℕ =>
          jumpDiscontinuity (((-1 : ℝ) ^ (2 * n)) / ((2 * n).succ : ℝ))) =
        fun _ : ℕ => (1 : ℝ) := by
    funext n
    exact h_even_values n
  have h_even_lim :
      Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 l) :=
    h_even_const ▸ (hlim.comp h_even_index)
  have h_odd_const :
      (fun n : ℕ =>
          jumpDiscontinuity (((-1 : ℝ) ^ (2 * n + 1)) /
            ((2 * n + 1).succ : ℝ))) =
        fun _ : ℕ => (-1 : ℝ) := by
    funext n
    exact h_odd_values n
  have h_odd_lim :
      Tendsto (fun _ : ℕ => (-1 : ℝ)) atTop (𝓝 l) :=
    h_odd_const ▸ (hlim.comp h_odd_index)
  have h1 :
      (1 : ℝ) = l :=
    tendsto_nhds_unique (f := fun _ : ℕ => (1 : ℝ))
      tendsto_const_nhds h_even_lim
  have hneg1 :
      (-1 : ℝ) = l :=
    tendsto_nhds_unique (f := fun _ : ℕ => (-1 : ℝ))
      tendsto_const_nhds h_odd_lim
  have : (1 : ℝ) = (-1 : ℝ) := h1.trans hneg1.symm
  exact (by norm_num : (1 : ℝ) ≠ -1) this

/-- The jump function is discontinuous at zero. -/
lemma not_continuousAt_jumpDiscontinuity_zero : ¬ ContinuousAt jumpDiscontinuity 0 := by
  intro hcont
  have h_inv :
      Tendsto (fun n : ℕ => (n.succ : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa [Nat.cast_succ, one_div] using
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hneg :
      Tendsto (fun n : ℕ => -((n.succ : ℝ)⁻¹)) atTop (𝓝 (0 : ℝ)) := by
    simpa using h_inv.neg
  have hcomp :
      Tendsto (fun n : ℕ => jumpDiscontinuity (-((n.succ : ℝ)⁻¹)))
        atTop (𝓝 (jumpDiscontinuity 0)) :=
    hcont.tendsto.comp hneg
  have hvalue :
      jumpDiscontinuity 0 = (-1 : ℝ) :=
    tendsto_nhds_unique
      (f := fun n : ℕ => jumpDiscontinuity (-((n.succ : ℝ)⁻¹)))
      hcomp jumpDiscontinuity_left_sequence
  have hzero : jumpDiscontinuity 0 = (1 : ℝ) := by
    simp [jumpDiscontinuity]
  have : (1 : ℝ) = (-1 : ℝ) := hzero.symm.trans hvalue
  exact (by norm_num : (1 : ℝ) ≠ -1) this

end Real
