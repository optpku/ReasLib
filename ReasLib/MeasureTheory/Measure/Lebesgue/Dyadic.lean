/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Dyadic partitions of the unit interval

At level `n`, the `2^n` half-open dyadic cells form a measurable
partition of `[0, 1)`. Each cell has Lebesgue mass `2⁻ⁿ` and splits
into the two consecutive cells indexed by `2k` and `2k + 1` at the
next level.
-/

public section

namespace MeasureTheory

noncomputable section

/-- The `k`-th dyadic half-open subinterval of `[0,1)` at level `n`. -/
@[expose] def dyadicInterval (n : ℕ) (k : Fin (2 ^ n)) : Set ℝ :=
  Set.Ico ((k : ℝ) / (2 : ℝ) ^ n) (((k : ℕ) + 1 : ℕ) / (2 : ℝ) ^ n)

/-- Every dyadic half-open cell is Borel measurable. -/
theorem measurableSet_dyadicInterval (n : ℕ) (k : Fin (2 ^ n)) :
    MeasurableSet (dyadicInterval n k) := by
  simp [dyadicInterval]

/-- Every dyadic cell is contained in the closed unit interval. -/
theorem dyadicInterval_subset_unitInterval (n : ℕ) (k : Fin (2 ^ n)) :
    dyadicInterval n k ⊆ Set.Icc (0 : ℝ) 1 := by
  -- The left endpoint is nonnegative and the right endpoint is at most `1`.
  intro x hx
  constructor
  · have hleft : 0 ≤ (k : ℝ) / (2 : ℝ) ^ n := by positivity
    exact hleft.trans hx.1
  · have hk : (((k : ℕ) + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast Nat.succ_le_of_lt k.2
    have hpow : 0 < (2 : ℝ) ^ n := by positivity
    have hright : (((k : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
      have := (strictMono_div_right_of_pos hpow).monotone hk
      simpa [hpow.ne'] using this
    exact hx.2.le.trans hright

/-- On `[0,1)`, the floor of `x * 2^n` is smaller than the number of level-`n` cells. -/
private theorem floorIndex_lt_twoPow {n : ℕ} {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ⌊x * (2 : ℝ) ^ n⌋₊ < 2 ^ n := by
  -- Multiply the strict upper bound `x < 1` by `2^n` before applying `Nat.floor_lt`.
  have hpow : 0 < (2 : ℝ) ^ n := by positivity
  have hx_scaled_lt : x * (2 : ℝ) ^ n < ((2 ^ n : ℕ) : ℝ) := by
    simpa using (mul_lt_mul_of_pos_right hx.2 hpow)
  simpa using
    (Nat.floor_lt' (pow_ne_zero n (by norm_num : (2 : ℕ) ≠ 0))).2 hx_scaled_lt

/-- On `[0,1)`, the floor of `x * 2^n` gives the index of a cell containing `x`. -/
private theorem mem_dyadicInterval_floorIndex {n : ℕ} {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    x ∈ Set.Ico ((⌊x * (2 : ℝ) ^ n⌋₊ : ℝ) / (2 : ℝ) ^ n)
      (((((⌊x * (2 : ℝ) ^ n⌋₊ : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)) := by
  -- Convert the floor bounds back to interval bounds by dividing through by `2^n`.
  let kNat : ℕ := ⌊x * (2 : ℝ) ^ n⌋₊
  have hpow : 0 < (2 : ℝ) ^ n := by positivity
  have hmul_nonneg : 0 ≤ x * (2 : ℝ) ^ n := mul_nonneg hx.1 hpow.le
  have hk_le : (kNat : ℝ) ≤ x * (2 : ℝ) ^ n := by
    simpa [kNat] using (Nat.floor_le hmul_nonneg)
  have hk_succ : x * (2 : ℝ) ^ n < (kNat : ℝ) + 1 := by
    simpa [kNat] using (Nat.lt_floor_add_one (x * (2 : ℝ) ^ n))
  constructor
  · change (kNat : ℝ) / (2 : ℝ) ^ n ≤ x
    rw [div_le_iff₀ hpow]
    simpa [kNat, mul_comm] using hk_le
  · change x < (((kNat + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n)
    rw [lt_div_iff₀ hpow]
    simpa [kNat, mul_comm, mul_left_comm, mul_assoc] using hk_succ

/-- The level-`n` dyadic cells cover exactly `[0,1)`. -/
theorem iUnion_dyadicInterval_eq_Ico (n : ℕ) :
    (⋃ k : Fin (2 ^ n), dyadicInterval n k) = Set.Ico (0 : ℝ) 1 := by
  -- Use the floor of `x * 2^n` to locate the unique dyadic cell containing `x`.
  ext x
  constructor
  · intro hx
    rcases Set.mem_iUnion.1 hx with ⟨k, hk⟩
    constructor
    · have hleft : 0 ≤ (k : ℝ) / (2 : ℝ) ^ n := by positivity
      exact hleft.trans hk.1
    · have hk' : (((k : ℕ) + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
        exact_mod_cast Nat.succ_le_of_lt k.2
      have hpow : 0 < (2 : ℝ) ^ n := by positivity
      have : (((k : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ 1 := by
        have := (strictMono_div_right_of_pos hpow).monotone hk'
        simpa [hpow.ne'] using this
      exact lt_of_lt_of_le hk.2 this
  · intro hx
    let k : Fin (2 ^ n) := ⟨⌊x * (2 : ℝ) ^ n⌋₊, floorIndex_lt_twoPow (n := n) hx⟩
    refine Set.mem_iUnion.2 ⟨k, ?_⟩
    simpa [dyadicInterval, k] using mem_dyadicInterval_floorIndex (n := n) hx

/-- Distinct dyadic cells at the same level are disjoint. -/
theorem dyadicInterval_disjoint {n : ℕ} {k l : Fin (2 ^ n)} (hkl : k ≠ l) :
    Disjoint (dyadicInterval n k) (dyadicInterval n l) := by
  have ordered {i j : Fin (2 ^ n)} (hij : i.val < j.val) :
      Disjoint (dyadicInterval n i) (dyadicInterval n j) := by
    refine Set.disjoint_left.2 ?_
    intro x hxi hxj
    have hpow : 0 < (2 : ℝ) ^ n := by positivity
    have hsep : (((i : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ≤ (j : ℝ) / (2 : ℝ) ^ n :=
      (strictMono_div_right_of_pos hpow).monotone (by exact_mod_cast Nat.succ_le_of_lt hij)
    exact not_lt_of_ge (hsep.trans hxj.1) hxi.2
  rcases lt_or_gt_of_ne (fun h : k.val = l.val ↦ hkl (Fin.ext h)) with h | h
  · exact ordered h
  · exact (ordered h).symm

/-- The real mass of each level-`n` dyadic cell under Lebesgue measure restricted to
`[0,1]` is `2⁻ⁿ`. -/
theorem dyadicInterval_measureReal (n : ℕ) (k : Fin (2 ^ n)) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).real (dyadicInterval n k) = ((2 : ℝ) ^ n)⁻¹ := by
  -- Restriction does not change the measure on subsets of `[0,1]`.
  have hsubset := dyadicInterval_subset_unitInterval n k
  rw [measureReal_def]
  rw [Measure.restrict_apply (μ := volume) (s := Set.Icc (0 : ℝ) 1)
      (t := dyadicInterval n k) (ht := measurableSet_dyadicInterval n k),
    Set.inter_eq_left.mpr hsubset, dyadicInterval, Real.volume_Ico]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hlength :
      ((((k : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) - (k : ℝ) / (2 : ℝ) ^ n =
        ((2 : ℝ) ^ n)⁻¹ := by
    field_simp [hpow.ne']
    norm_num
  have hlength_nonneg :
      0 ≤ ((((k : ℕ) + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) - (k : ℝ) / (2 : ℝ) ^ n := by
    rw [hlength]
    positivity
  rw [ENNReal.toReal_ofReal hlength_nonneg, hlength]

/-- The dyadic cell of index `k` is the union of the two next-level cells of indices
`2*k` and `2*k+1`. -/
theorem dyadicInterval_split_succ (n : ℕ) (k : Fin (2 ^ n)) :
    let k₀ : Fin (2 ^ (n + 1)) := ⟨2 * (k : ℕ), by
      have hk : 2 * (k : ℕ) < 2 * 2 ^ n := Nat.mul_lt_mul_of_pos_left k.2 (by omega)
      simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hk⟩
    let k₁ : Fin (2 ^ (n + 1)) := ⟨2 * (k : ℕ) + 1, by
      have hk : 2 * (k : ℕ) + 1 < 2 * 2 ^ n := by omega
      simpa [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hk⟩
    dyadicInterval n k = dyadicInterval (n + 1) k₀ ∪ dyadicInterval (n + 1) k₁ := by
  dsimp [dyadicInterval]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hpow_succ : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
  push_cast
  have hleft : (2 * (k : ℝ)) / (2 : ℝ) ^ (n + 1) = (k : ℝ) / (2 : ℝ) ^ n := by
    rw [pow_succ]
    field_simp
  have hright : (2 * (k : ℝ) + 1 + 1) / (2 : ℝ) ^ (n + 1) =
      ((k : ℝ) + 1) / (2 : ℝ) ^ n := by
    rw [pow_succ]
    field_simp
    ring
  rw [← hleft, ← hright, Set.Ico_union_Ico_eq_Ico]
  · exact (div_le_div_iff_of_pos_right hpow_succ).2 (by linarith)
  · exact (div_le_div_iff_of_pos_right hpow_succ).2 (by linarith)

end

end MeasureTheory
