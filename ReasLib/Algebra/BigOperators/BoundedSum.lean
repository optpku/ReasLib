/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Bounds for finite sums of nonnegative reals

Every real number between zero and the sum of a finite vector of nonnegative
weights can be realized by a vector with each coordinate between zero and its
corresponding weight. For a nonnegative sequence, summing adjacent pairs of terms
within a finite prefix gives at most twice the sum over that prefix.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 7.3. The bounded-weight construction is used in the ReasBook
  formalization of flow cover inequalities.
-/

public section

open scoped BigOperators

protected theorem Fin.Internal.abs_sum_le_mul
    (n : ℕ) {f : Fin n → ℝ} {C : ℝ} (h : ∀ i, |f i| ≤ C) :
    |∑ i, f i| ≤ (n : ℝ) * C := by
  calc
    |∑ i, f i| ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, C := Finset.sum_le_sum fun i _ => h i
    _ = (n : ℝ) * C := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- A nonnegative finite weight vector with total at least `d` contains a
bounded nonnegative subvector summing exactly to `d`. -/
theorem Fin.exists_bounded_sum_eq
    {t : ℕ} (w : Fin t → ℝ)
    (hw_nonneg : ∀ i, 0 ≤ w i) {d : ℝ}
    (hd_nonneg : 0 ≤ d) (hd_le : d ≤ ∑ i, w i) :
    ∃ y : Fin t → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ i, y i ≤ w i) ∧ ∑ i, y i = d := by
  revert d
  induction t with
  | zero =>
      intro d hd_nonneg hd_le
      -- In the empty case the only possible target sum is `0`.
      have hd_le_zero : d ≤ 0 := by
        simpa using hd_le
      have hd_zero : d = 0 := by
        linarith
      refine ⟨fun i ↦ Fin.elim0 i, ?_, ?_, ?_⟩
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
      · simp [hd_zero]
  | succ t ih =>
      intro d hd_nonneg hd_le
      let front : Fin t → ℝ := fun i ↦ w i.castSucc
      let frontSum : ℝ := ∑ i : Fin t, front i
      have htotal :
          ∑ i : Fin (t + 1), w i = frontSum + w (Fin.last t) := by
        -- Split the sum into the first `t` coordinates and the last coordinate.
        simp [front, frontSum, Fin.sum_univ_castSucc]
      by_cases hfront : d ≤ frontSum
      · obtain ⟨yFront, hyFront_nonneg, hyFront_le, hyFront_sum⟩ :=
          ih
            (fun i ↦ w i.castSucc)
            (by
              intro i
              exact hw_nonneg i.castSucc)
            hd_nonneg
            hfront
        refine ⟨Fin.snoc yFront 0, ?_, ?_, ?_⟩
        · -- Keep the recursive fill on the front coordinates and set the last coordinate to `0`.
          intro i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp
          · simpa [Fin.snoc_castSucc] using hyFront_nonneg j
        · -- The front coordinates stay bounded by the recursion, and the last one is trivial.
          intro i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · have hw_last_nonneg : 0 ≤ w (Fin.last t) := hw_nonneg (Fin.last t)
            simpa [Fin.snoc_last] using hw_last_nonneg
          · simpa [Fin.snoc_castSucc] using hyFront_le j
        · -- The sum is unchanged because the new last coordinate is zero.
          simp [Fin.sum_univ_castSucc, hyFront_sum]
      · have hfront_lt : frontSum < d := lt_of_not_ge hfront
        have hres_nonneg : 0 ≤ d - frontSum := by
          linarith
        have hres_le_last : d - frontSum ≤ w (Fin.last t) := by
          rw [htotal] at hd_le
          linarith
        refine ⟨Fin.snoc (fun i ↦ w i.castSucc) (d - frontSum), ?_, ?_, ?_⟩
        · -- Use the original front weights and put the residual demand on the last coordinate.
          intro i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simpa using hres_nonneg
          · simpa [Fin.snoc_castSucc] using hw_nonneg j.castSucc
        · -- The front coordinates are tight, and the last coordinate is bounded by the tail weight.
          intro i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simpa [Fin.snoc_last, frontSum] using hres_le_last
          · simp [Fin.snoc_castSucc]
        · -- The front sum plus the residual last coordinate adds back up to `d`.
          simp [front, frontSum, Fin.sum_univ_castSucc]

/-- Adjacent nonnegative energies over a finite
prefix are bounded by twice the corresponding full-range energy. -/
theorem Finset.sum_adjacent_le_two_range
    (a : ℕ → ℝ) (K : ℕ) (hK : 2 ≤ K)
    (ha : ∀ k, 0 ≤ a k) :
    (∑ k ∈ Finset.Ico 1 K, (a k + a (k - 1))) ≤
      2 * ∑ k ∈ Finset.range K, a k := by
  have hshift :
      (∑ k ∈ Finset.Ico 1 K, a (k - 1)) =
        ∑ j ∈ Finset.range (K - 1), a j := by
    rw [Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.add_comm 1 j, Nat.add_sub_cancel]
  have hsubset : Finset.range (K - 1) ⊆ Finset.range K := by
    intro j hj
    simp only [Finset.mem_range] at hj ⊢
    omega
  have hrange :
      (∑ j ∈ Finset.range (K - 1), a j) ≤
        ∑ j ∈ Finset.range K, a j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun j _ _ ↦ ha j)
  have hsplit :
      (∑ j ∈ Finset.range K, a j) =
        a 0 + ∑ k ∈ Finset.Ico 1 K, a k := by
    have hKpos : 1 ≤ K := by omega
    rw [Finset.sum_range_eq_add_Ico a hKpos]
  rw [Finset.sum_add_distrib, hshift]
  rw [hsplit] at hrange ⊢
  linarith [ha 0, hrange]

end
