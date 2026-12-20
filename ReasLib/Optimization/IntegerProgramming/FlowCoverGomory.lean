/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Fin.Tuple.Basic
public import ReasLib.Optimization.IntegerProgramming.FlowCover
public import ReasLib.Optimization.IntegerProgramming.GomoryMixedInteger
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A Gomory mixed-integer representation of a flow-cover inequality

A flow-cover bound is equivalent to a single normalized Gomory mixed-integer
inequality evaluated on two blocks. The integer block consists of the complemented
selectors and the continuous block consists of the capacity slacks. The tableau
row has right-hand side `1 / 2`, with coefficients determined by the cover excess
and equal to zero off the cover.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 7.
-/

public section

open scoped BigOperators

variable {n : ℕ}

/-- The Gomory row encoding the two normalized flow-cover slack blocks. On the cover, its
integer block uses half the capped capacity divided by `lam`, and its continuous block
uses half the reciprocal of `lam`. Both blocks vanish off the cover. -/
@[expose] noncomputable def flow_cover_gomory_row
    (a : Fin n → ℝ) (C : Finset (Fin n)) (lam : ℝ) : Fin (n + n) → ℝ :=
  Fin.append
    (fun j ↦ if j ∈ C then (1 / 2 : ℝ) * (min (a j) lam / lam) else 0)
    (fun j ↦ if j ∈ C then (1 / 2 : ℝ) * (1 / lam) else 0)

/-- For nonnegative capacities and positive `lam`, the Gomory coefficient with right-hand
side `1 / 2` in the integer block is the capped capacity divided by `lam` on the cover
and zero elsewhere. -/
lemma flow_cover_gomory_coefficient_castAdd
    (a : Fin n → ℝ) (C : Finset (Fin n)) (lam : ℝ)
    (hlam : 0 < lam) (ha_nonneg : ∀ j, 0 ≤ a j)
    (hhalf : 0 < Int.fract (1 / 2 : ℝ)) (j : Fin n) :
    gomory_mixed_integer_inequality_coefficient
        (Finset.univ.image (Fin.castAdd n)) (flow_cover_gomory_row a C lam)
        (1 / 2 : ℝ) hhalf (Fin.castAdd n j) =
      if j ∈ C then min (a j) lam / lam else 0 := by
  have hmem : Fin.castAdd n j ∈ Finset.univ.image (Fin.castAdd n) := by
    simp
  have hfract_half : Int.fract (1 / 2 : ℝ) = 1 / 2 := by
    exact Int.fract_eq_self.mpr (by norm_num)
  by_cases hj : j ∈ C
  · have hratio_nonneg : 0 ≤ min (a j) lam / lam :=
      div_nonneg (le_min (ha_nonneg j) hlam.le) hlam.le
    have hratio_le_one : min (a j) lam / lam ≤ 1 :=
      (div_le_one hlam).mpr (min_le_right (a j) lam)
    have halpha_nonneg : 0 ≤ (1 / 2 : ℝ) * (min (a j) lam / lam) :=
      mul_nonneg (by norm_num) hratio_nonneg
    have halpha_lt_one : (1 / 2 : ℝ) * (min (a j) lam / lam) < 1 := by
      nlinarith
    have hfract_alpha :
        Int.fract ((1 / 2 : ℝ) * (min (a j) lam / lam)) =
          (1 / 2 : ℝ) * (min (a j) lam / lam) :=
      Int.fract_eq_self.mpr ⟨halpha_nonneg, halpha_lt_one⟩
    have hbranch :
        Int.fract ((1 / 2 : ℝ) * (min (a j) lam / lam)) ≤
          Int.fract (1 / 2 : ℝ) := by
      rw [hfract_alpha, hfract_half]
      nlinarith
    -- Both fractional parts are explicit, so the first integer coefficient branch cancels `1/2`.
    rw [gomory_mixed_integer_inequality_coefficient_eq, ite_eq_left hmem]
    simp only [flow_cover_gomory_row, Fin.append_left, ite_eq_left hj, hfract_alpha, hfract_half]
    rw [ite_eq_left (by nlinarith [hratio_le_one])]
    ring
  · -- Off the cover the chosen row entry, hence its GMI coefficient, is zero.
    rw [gomory_mixed_integer_inequality_coefficient_eq, ite_eq_left hmem]
    simp only [flow_cover_gomory_row, Fin.append_left, ite_eq_right hj, Int.fract_zero, hfract_half,
      zero_div]
    norm_num

/-- For positive `lam`, the Gomory coefficient with right-hand side `1 / 2` in the
continuous block is the reciprocal of `lam` on the cover and zero elsewhere. -/
lemma flow_cover_gomory_coefficient_natAdd
    (a : Fin n → ℝ) (C : Finset (Fin n)) (lam : ℝ)
    (hlam : 0 < lam) (hhalf : 0 < Int.fract (1 / 2 : ℝ)) (j : Fin n) :
    gomory_mixed_integer_inequality_coefficient
        (Finset.univ.image (Fin.castAdd n)) (flow_cover_gomory_row a C lam)
        (1 / 2 : ℝ) hhalf (Fin.natAdd n j) =
      if j ∈ C then 1 / lam else 0 := by
  have hnotmem : Fin.natAdd n j ∉ Finset.univ.image (Fin.castAdd n) := by
    intro hjmem
    rcases Finset.mem_image.mp hjmem with ⟨i, hi, hij⟩
    have hval := congrArg Fin.val hij
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
    omega
  have hfract_half : Int.fract (1 / 2 : ℝ) = 1 / 2 := by
    exact Int.fract_eq_self.mpr (by norm_num)
  by_cases hj : j ∈ C
  · have hrow_nonneg : 0 ≤ (1 / 2 : ℝ) * (1 / lam) :=
      mul_nonneg (by norm_num) (one_div_nonneg.mpr hlam.le)
    -- The second block is continuous and nonnegative, so its coefficient divides by `1/2`.
    rw [gomory_mixed_integer_inequality_coefficient_eq, ite_eq_right hnotmem]
    simp only [flow_cover_gomory_row, Fin.append_right, ite_eq_left hj, ite_eq_left hrow_nonneg, hfract_half]
    ring
  · -- Off the cover the continuous row entry is zero as well.
    rw [gomory_mixed_integer_inequality_coefficient_eq, ite_eq_right hnotmem]
    simp only [flow_cover_gomory_row, Fin.append_right, ite_eq_right hj, zero_div]
    norm_num

/-- For nonnegative capacities and positive `lam`, the Gomory weighted sum on `Fin.append u v`
splits into two sums over the cover. The weights for `u` are the capped capacities
divided by `lam`, and the weights for `v` are the reciprocal of `lam`. -/
lemma flow_cover_gomory_weighted_sum_eq
    (a : Fin n → ℝ) (C : Finset (Fin n)) (lam : ℝ)
    (u v : Fin n → ℝ) (hlam : 0 < lam) (ha_nonneg : ∀ j, 0 ≤ a j)
    (hhalf : 0 < Int.fract (1 / 2 : ℝ)) :
    (∑ i : Fin (n + n),
        gomory_mixed_integer_inequality_coefficient
            (Finset.univ.image (Fin.castAdd n)) (flow_cover_gomory_row a C lam)
            (1 / 2 : ℝ) hhalf i * Fin.append u v i) =
      (∑ j ∈ C, (min (a j) lam / lam) * u j) +
        ∑ j ∈ C, (1 / lam) * v j := by
  classical
  -- Split `Fin (n+n)`, apply the two block formulas, and discard the zero terms off `C`.
  rw [Fin.sum_univ_add]
  simp only [flow_cover_gomory_coefficient_castAdd a C lam hlam ha_nonneg hhalf,
    flow_cover_gomory_coefficient_natAdd a C lam hlam hhalf, Fin.append_left, Fin.append_right,
    ite_mul, zero_mul]
  simp

/-- For nonnegative capacities and budget and a flow cover, the single-node flow-cover
bound is realized by one Gomory mixed integer inequality on all real pairs `(x, y)`.
The encoding uses the complemented selectors `1 - x` as the integer block and the
capacity slacks `a j * x j - y j` as the continuous block. -/
theorem flow_cover_inequality_is_gomory_mixed_integer
    (a : Fin n → ℝ) (b : ℝ) (C : Finset (Fin n))
    (ha_nonneg : ∀ j, 0 ≤ a j) (hb_nonneg : 0 ≤ b)
    (hC : IsFlowCover a b C) :
    ∃ α : Fin (n + n) → ℝ, ∃ β : ℝ, ∃ hβ : 0 < Int.fract β,
      ∀ p : (Fin n → ℝ) × (Fin n → ℝ),
        flow_cover_value a b C p ≤ b ↔
          Fin.append (fun j ↦ 1 - p.1 j) (fun j ↦ a j * p.1 j - p.2 j) ∈
            gomory_mixed_integer_inequality (Finset.univ.image (Fin.castAdd n)) α β hβ := by
  have hlam : 0 < flow_cover_excess a b C := flow_cover_excess_pos a b C hC
  have hhalf : 0 < Int.fract (1 / 2 : ℝ) := by
    rw [Int.fract_eq_self.mpr (by norm_num)]
    norm_num
  refine ⟨flow_cover_gomory_row a C (flow_cover_excess a b C), (1 / 2 : ℝ), hhalf, ?_⟩
  intro p
  -- Membership reduces to the weighted normalized slack, which is exactly the flow-cover bound.
  rw [mem_gomory_mixed_integer_inequality_iff]
  rw [flow_cover_gomory_weighted_sum_eq a C (flow_cover_excess a b C)
    (fun j ↦ 1 - p.1 j) (fun j ↦ a j * p.1 j - p.2 j) hlam ha_nonneg hhalf]
  exact flow_cover_value_le_iff_normalized_slack a b C p hlam
