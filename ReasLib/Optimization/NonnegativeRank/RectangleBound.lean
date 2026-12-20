/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.RectangleTrace
public import ReasLib.Optimization.NonnegativeRank

/-!
# Rectangle trace bounds on nonnegative rank

For a nonnegative matrix `S` and a real weight matrix `W`, the trace pairing
is bounded above by the nonnegative rank of `S` times its entrywise sup norm
and the maximum weight of a rectangle of entries of `W`. The proof bounds the
contribution of each nonnegative outer product in a minimal decomposition.
When the product of the rectangle maximum and the norm is positive, dividing
the trace pairing by that product gives a lower bound on the rank.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014),
  Section 4.10.3.
-/

public section

open scoped BigOperators Matrix Matrix.Norms.Elementwise NonnegativeRankNotation

namespace Matrix

/-- In a sum of entrywise-nonnegative outer products, the product of the sup norms
of the two factors of each summand is bounded by the entrywise sup norm of the sum. -/
lemma norm_mul_norm_le_entrywiseNorm_of_nonnegative_sum
    {m n t : ℕ}
    {S : Matrix (Fin m) (Fin n) ℝ}
    {U : Fin t → Fin m → ℝ}
    {V : Fin t → Fin n → ℝ}
    (hU : ∀ h i, 0 ≤ U h i)
    (hV : ∀ h j, 0 ≤ V h j)
    (hS : S = ∑ h, Matrix.vecMulVec (U h) (V h)) :
    ∀ h, ‖U h‖ * ‖V h‖ ≤ ‖S‖ := by
  intro h
  by_cases hm : m = 0
  · have hUh : ‖U h‖ = 0 := by
      -- If there are no row indices, every row factor is the zero function.
      subst hm
      simp [Pi.norm_def]
    simp [hUh]
  · by_cases hn : n = 0
    · have hVh : ‖V h‖ = 0 := by
        -- If there are no column indices, every column factor is the zero function.
        subst hn
        simp [Pi.norm_def]
      simp [hVh]
    · have hm_pos : 0 < m := Nat.pos_iff_ne_zero.mpr hm
      have hn_pos : 0 < n := Nat.pos_iff_ne_zero.mpr hn
      let i0 : Fin m := ⟨0, hm_pos⟩
      let j0 : Fin n := ⟨0, hn_pos⟩
      obtain ⟨iMax, -, hiMax⟩ := Finset.exists_max_image Finset.univ (U h) ⟨i0, by simp⟩
      obtain ⟨jMax, -, hjMax⟩ := Finset.exists_max_image Finset.univ (V h) ⟨j0, by simp⟩
      have hU_norm : ‖U h‖ = U h iMax := by
        -- The row factor is nonnegative, so its sup norm is attained at a maximizing coordinate.
        calc
          ‖U h‖ = ↑(Finset.univ.sup fun i : Fin m ↦ ‖U h i‖₊) := Pi.norm_def (U h)
          _ = ↑‖U h iMax‖₊ := by
            congr 1
            apply le_antisymm
            · refine Finset.sup_le ?_
              intro i hi
              rw [Real.nnnorm_of_nonneg (hU h i), Real.nnnorm_of_nonneg (hU h iMax)]
              exact hiMax i hi
            · exact Finset.le_sup (f := fun i : Fin m ↦ ‖U h i‖₊) (by simp)
          _ = U h iMax := by
            simp [Real.nnnorm_of_nonneg (hU h iMax)]
      have hV_norm : ‖V h‖ = V h jMax := by
        -- The same maximizing-coordinate argument applies to the column factor.
        calc
          ‖V h‖ = ↑(Finset.univ.sup fun j : Fin n ↦ ‖V h j‖₊) := Pi.norm_def (V h)
          _ = ↑‖V h jMax‖₊ := by
            congr 1
            apply le_antisymm
            · refine Finset.sup_le ?_
              intro j hj
              rw [Real.nnnorm_of_nonneg (hV h j), Real.nnnorm_of_nonneg (hV h jMax)]
              exact hjMax j hj
            · exact Finset.le_sup (f := fun j : Fin n ↦ ‖V h j‖₊) (by simp)
          _ = V h jMax := by
            simp [Real.nnnorm_of_nonneg (hV h jMax)]
      have h_entry_le : U h iMax * V h jMax ≤ S iMax jMax := by
        -- Compare the chosen rank-one entry with the corresponding entry of the whole sum.
        rw [hS]
        have hsum :
            (∑ h', Matrix.vecMulVec (U h') (V h')) iMax jMax =
              ∑ h', U h' iMax * V h' jMax := by
          simpa [Matrix.vecMulVec] using
            (Matrix.sum_apply iMax jMax Finset.univ (fun h' ↦ Matrix.vecMulVec (U h') (V h')))
        rw [hsum]
        simpa using
          (Finset.single_le_sum
            (s := Finset.univ)
            (f := fun h' : Fin t ↦ U h' iMax * V h' jMax)
            (fun h' _ ↦ mul_nonneg (hU h' iMax) (hV h' jMax))
            (by simp : h ∈ Finset.univ))
      have hS_nonneg : 0 ≤ S iMax jMax := by
        -- The ambient entry is nonnegative because it dominates a nonnegative summand entry.
        exact le_trans (mul_nonneg (hU h iMax) (hV h jMax)) h_entry_le
      -- Bound the maximizing entry of the summand by the sup norm of the sum.
      calc
        ‖U h‖ * ‖V h‖ = U h iMax * V h jMax := by rw [hU_norm, hV_norm]
        _ ≤ S iMax jMax := h_entry_le
        _ = ‖S iMax jMax‖ := by rw [Real.norm_of_nonneg hS_nonneg]
        _ ≤ ‖S‖ := Matrix.norm_entry_le_entrywise_sup_norm S

/-- The trace pairing of `W` with a nonnegative matrix is at most its nonnegative
rank times the relaxed rectangle trace maximum of `W` times its entrywise sup norm. -/
private theorem trace_le_nonnegative_rank_mul_rectangleTraceRelaxedMax_mul_norm
    {m n : ℕ}
    (S : Matrix.Nonnegative (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.trace (W * Sᵀ) ≤
      (rank₊ S : ℝ) *
        (rectangleTraceRelaxedMax W * ‖fun i j ↦ (S : Matrix (Fin m) (Fin n) ℝ) i j‖) := by
  obtain ⟨U, V, hU, hV, hS⟩ := (nonnegative_rank_isLeast_nonnegative_rank_one_sum_count S).1
  have hterm :
      ∀ h : Fin (rank₊ S),
        Matrix.trace (W * (Matrix.vecMulVec (U h) (V h))ᵀ) ≤
          rectangleTraceRelaxedMax W * (‖U h‖ * ‖V h‖) := by
    intro h
    -- Apply the normalized unit-box bound to each nonnegative rank-one summand.
    exact trace_vecMulVec_le_rectangleTraceRelaxedMax_mul_norm_mul_norm W
      (hU h) (hV h)
  have hscale :
      ∀ h : Fin (rank₊ S),
        ‖U h‖ * ‖V h‖ ≤ ‖fun i j ↦ (S : Matrix (Fin m) (Fin n) ℝ) i j‖ :=
    norm_mul_norm_le_entrywiseNorm_of_nonnegative_sum hU hV hS
  have hrelax_nonneg : 0 ≤ rectangleTraceRelaxedMax W :=
    rectangleTraceRelaxedMax_nonneg W
  calc
    Matrix.trace (W * Sᵀ)
        = Matrix.trace (W * (∑ h, Matrix.vecMulVec (U h) (V h))ᵀ) := by
            exact congrArg
              (fun A : Matrix (Fin m) (Fin n) ℝ ↦ Matrix.trace (W * Aᵀ)) hS
    _ = Matrix.trace (W * ∑ h, (Matrix.vecMulVec (U h) (V h))ᵀ) := by
          rw [Matrix.transpose_sum]
    _ = Matrix.trace (∑ h, W * (Matrix.vecMulVec (U h) (V h))ᵀ) := by
          rw [Matrix.mul_sum]
    _ = ∑ h, Matrix.trace (W * (Matrix.vecMulVec (U h) (V h))ᵀ) := by
          rw [Matrix.trace_sum]
    _ ≤ ∑ h, rectangleTraceRelaxedMax W * (‖U h‖ * ‖V h‖) := by
          refine Finset.sum_le_sum ?_
          intro h hh
          exact hterm h
    _ ≤ ∑ h, rectangleTraceRelaxedMax W * ‖fun i j ↦ (S : Matrix (Fin m) (Fin n) ℝ) i j‖ := by
          refine Finset.sum_le_sum ?_
          intro h hh
          exact mul_le_mul_of_nonneg_left (hscale h) hrelax_nonneg
    _ = (rank₊ S : ℝ) *
          (rectangleTraceRelaxedMax W * ‖fun i j ↦ (S : Matrix (Fin m) (Fin n) ℝ) i j‖) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_left_comm]

/-- The trace pairing `Matrix.trace (W * Sᵀ)` of an arbitrary real matrix `W` with an
entrywise-nonnegative matrix `S` is at most the nonnegative rank of `S` times
the rectangle trace maximum of `W` times the entrywise sup norm of `S`.
The maximum includes the zero rectangle, obtained from an empty row or column set.
The entrywise sup norm is the sup norm of the underlying function of row and column indices. -/
theorem trace_le_nonnegative_rank_mul_rectangleTraceMax_mul_norm
    {m n : ℕ}
    (S : Matrix.Nonnegative (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.trace (W * Sᵀ) ≤
      (rank₊ S : ℝ) *
        (rectangleTraceMax W * ‖fun i j ↦ (S : Matrix (Fin m) (Fin n) ℝ) i j‖) := by
  have haux := trace_le_nonnegative_rank_mul_rectangleTraceRelaxedMax_mul_norm S W
  have hnorm_nonneg :
      0 ≤ ‖fun i j ↦ (S : Matrix (Fin m) (Fin n) ℝ) i j‖ := norm_nonneg _
  have hcompare :
      rectangleTraceRelaxedMax W * ‖fun i j ↦ (S : Matrix (Fin m) (Fin n) ℝ) i j‖ ≤
        rectangleTraceMax W * ‖fun i j ↦ (S : Matrix (Fin m) (Fin n) ℝ) i j‖ := by
    -- Replace the relaxed maximum by the genuine rectangle maximum after the rounding lemma.
    exact mul_le_mul_of_nonneg_right
      (rectangleTraceRelaxedMax_le_rectangleTraceMax W)
      hnorm_nonneg
  have hrank_nonneg : 0 ≤ (rank₊ S : ℝ) := by
    exact_mod_cast Nat.zero_le (rank₊ S)
  calc
    Matrix.trace (W * Sᵀ)
        ≤ (rank₊ S : ℝ) *
            (rectangleTraceRelaxedMax W * ‖fun i j ↦ (S : Matrix (Fin m) (Fin n) ℝ) i j‖) :=
          haux
    _ ≤ (rank₊ S : ℝ) *
          (rectangleTraceMax W * ‖fun i j ↦ (S : Matrix (Fin m) (Fin n) ℝ) i j‖) := by
            exact mul_le_mul_of_nonneg_left hcompare hrank_nonneg

/-- If the rectangle trace maximum of `W` times the entrywise sup norm of `S` is
positive, dividing the trace pairing by this product gives a lower bound on the
nonnegative rank of `S`. -/
theorem nonnegative_rank_ge_trace_div_rectangleTraceMax_mul_norm
    {m n : ℕ}
    (S : Matrix.Nonnegative (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin m) (Fin n) ℝ)
    (hden :
      0 < rectangleTraceMax W * ‖fun i j ↦ (S : Matrix (Fin m) (Fin n) ℝ) i j‖) :
    (rank₊ S : ℝ) ≥
      Matrix.trace (W * Sᵀ) /
        (rectangleTraceMax W * ‖fun i j ↦ (S : Matrix (Fin m) (Fin n) ℝ) i j‖) := by
  -- Divide the multiplicative inequality by the positive denominator.
  simpa [ge_iff_le, mul_comm, mul_left_comm, mul_assoc] using
    (div_le_iff₀ hden).2 (trace_le_nonnegative_rank_mul_rectangleTraceMax_mul_norm S W)

end Matrix
