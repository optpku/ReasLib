/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import ReasLib.Analysis.Matrix.FrobeniusInner
public import ReasLib.LinearAlgebra.Matrix.Circulant

/-!
# Frobenius orthogonality of real circulant shifts

The singleton-generator circulants are pairwise orthogonal for the real Frobenius inner
product. Scaling the first `n` powers of the circulant right shift by `1 / √n` gives an
orthonormal family.
-/

public section

open scoped BigOperators Matrix Matrix.Norms.Frobenius

namespace Matrix

/-- The real singleton-generator circulants are pairwise orthogonal in the Frobenius inner
product, and each has squared Frobenius norm `n`. -/
theorem inner_circulant_single_circulant_single {n : ℕ} (j k : Fin n) :
    inner ℝ (circulant (Pi.single j (1 : ℝ))) (circulant (Pi.single k (1 : ℝ))) =
      if j = k then (n : ℝ) else 0 := by
  cases n with
  | zero => exact j.elim0
  | succ n =>
      rw [frobenius_inner_eq_sum_mul, Finset.sum_comm]
      simp only [circulant_single_one_apply]
      have hcol (x : Fin (n + 1)) :
          (∑ i : Fin (n + 1), (if i = x + j then (1 : ℝ) else 0) *
            (if i = x + k then 1 else 0)) = if j = k then 1 else 0 := by
        rw [Finset.sum_eq_single (x + j)]
        · by_cases h : j = k
          · subst k
            simp
          · have hshift : x + j ≠ x + k := fun h' ↦ h (add_left_cancel h')
            simp [h, hshift]
        · intro i _ hi
          simp [hi]
        · simp
      simp_rw [hcol]
      by_cases h : j = k <;> simp [h]

/-- The powers of the circulant right shift indexed by `Fin n`, scaled by `1 / √n`,
form an orthonormal family for the real Frobenius inner product. -/
theorem orthonormal_circulantRightShift_powers {n : ℕ} :
    Orthonormal ℝ (fun j : Fin n ↦
      (1 / Real.sqrt (n : ℝ)) •
        ((circulantRightShift n : Matrix (Fin n) (Fin n) ℝ) ^ (j : ℕ))) := by
  rw [orthonormal_iff_ite]
  intro j k
  simp only [circulantRightShift_pow_eq_circulant_single_one, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial, inner_circulant_single_circulant_single]
  by_cases h : j = k
  · have hn : 0 < (n : ℝ) := by
      exact_mod_cast lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
    rw [ite_eq_left h, ite_eq_left h, ← mul_assoc, ← pow_two, div_pow, one_pow,
      Real.sq_sqrt (le_of_lt hn), div_mul_cancel₀ _ (ne_of_gt hn)]
  · simp [h]

end Matrix
