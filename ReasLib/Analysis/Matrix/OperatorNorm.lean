/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

namespace Matrix

section

variable {m n : ℕ}

/-- The maximum absolute column sum of a real matrix, as a real number. -/
def maxAbsColumnSum (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ((Finset.univ : Finset (Fin n)).sup fun j : Fin n ↦
    ∑ i : Fin m, ‖A i j‖₊ : NNReal)

/-- The maximum absolute column sum is the real coercion of the finite supremum of the
nonnegative column sums. -/
@[simp] theorem maxAbsColumnSum_eq_sup (A : Matrix (Fin m) (Fin n) ℝ) :
    maxAbsColumnSum A =
      ((Finset.univ : Finset (Fin n)).sup fun j : Fin n ↦
        ∑ i : Fin m, ‖A i j‖₊ : NNReal) := rfl

/-- The nonnegative operator norm of a real matrix between coordinate ℓ¹ spaces equals
the supremum of its absolute column sums. -/
theorem induced_l1_opNNNorm_eq_max_column_sum (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖(A.toLpLin 1 1).toContinuousLinearMap‖₊ =
      ((Finset.univ : Finset (Fin n)).sup fun j : Fin n ↦
        ∑ i : Fin m, ‖A i j‖₊) := by
  -- Work with the nonnegative operator norm so positivity is built into the bounds.
  let φ : WithLp 1 (Fin n → ℝ) →L[ℝ] WithLp 1 (Fin m → ℝ) :=
    (A.toLpLin 1 1).toContinuousLinearMap
  let colSum : Fin n → NNReal := fun j ↦ ∑ i : Fin m, ‖A i j‖₊
  let M : NNReal := (Finset.univ : Finset (Fin n)).sup colSum
  -- Expand the `ℓ¹` norm of `A *ᵥ x`, apply the triangle inequality rowwise,
  -- and then factor out the maximal column sum.
  have h_upper : ∀ x : WithLp 1 (Fin n → ℝ), ‖φ x‖₊ ≤ M * ‖x‖₊ := by
    intro x
    calc
      ‖φ x‖₊ = ∑ i : Fin m, ‖(A *ᵥ x.ofLp) i‖₊ := by
        simp [φ, PiLp.nnnorm_eq_of_L1]
      _ ≤ ∑ i : Fin m, ∑ j : Fin n, ‖A i j * x.ofLp j‖₊ := by
        refine Finset.sum_le_sum ?_
        intro i hi
        simpa [Matrix.mulVec] using
          nnnorm_sum_le (Finset.univ : Finset (Fin n)) (fun j : Fin n ↦ A i j * x.ofLp j)
      _ = ∑ j : Fin n, (∑ i : Fin m, ‖A i j‖₊) * ‖x.ofLp j‖₊ := by
        rw [Finset.sum_comm]
        congr with j
        rw [Finset.sum_mul]
        congr with i
        simp
      _ ≤ ∑ j : Fin n, M * ‖x.ofLp j‖₊ := by
        refine Finset.sum_le_sum ?_
        intro j hj
        have h_col_le : colSum j ≤ M := by
          simpa [M] using
            (Finset.univ : Finset (Fin n)).le_sup (by simp : j ∈ (Finset.univ : Finset (Fin n)))
        simpa using mul_le_mul_left h_col_le ‖x.ofLp j‖₊
      _ = M * ‖x‖₊ := by
        rw [← Finset.mul_sum]
        simp [PiLp.nnnorm_eq_of_L1]
  -- Test the operator on a standard basis vector to recover each column sum.
  have h_lower : M ≤ ‖φ‖₊ := by
    refine Finset.sup_le_iff.mpr ?_
    intro j hj
    let e : WithLp 1 (Fin n → ℝ) := WithLp.toLp 1 (Pi.single j (1 : ℝ))
    have h_image : φ e = WithLp.toLp 1 (A.col j) := by
      simpa [e, φ, Matrix.mulVec_single_one] using
        (Matrix.toLpLin_toLp 1 1 A (Pi.single j (1 : ℝ)))
    have h_col : ‖WithLp.toLp 1 (A.col j)‖₊ = ∑ i : Fin m, ‖A i j‖₊ := by
      simp [PiLp.nnnorm_eq_of_L1, Matrix.col]
    have h_basis : ‖e‖₊ = 1 := by
      simp [e]
    calc
      ∑ i : Fin m, ‖A i j‖₊ = ‖φ e‖₊ := by
        rw [h_image, h_col]
      _ ≤ ‖φ‖₊ * ‖e‖₊ := ContinuousLinearMap.le_opNNNorm φ e
      _ = ‖φ‖₊ := by
        rw [h_basis, mul_one]
  -- The upper and lower bounds identify the exact `ℓ¹` operator norm.
  exact le_antisymm (ContinuousLinearMap.opNNNorm_le_bound φ M h_upper) h_lower

/-- The operator norm of a real matrix between coordinate ℓ¹ spaces equals its maximum
absolute column sum. -/
theorem induced_l1_norm_eq_max_column_sum (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖(A.toLpLin 1 1).toContinuousLinearMap‖ = maxAbsColumnSum A := by
  have h_eq : ‖(A.toLpLin 1 1).toContinuousLinearMap‖₊ =
      ((Finset.univ : Finset (Fin n)).sup fun j : Fin n ↦
        ∑ i : Fin m, ‖A i j‖₊) :=
    induced_l1_opNNNorm_eq_max_column_sum A
  simpa [maxAbsColumnSum] using congrArg (fun t : NNReal ↦ (t : ℝ)) h_eq

end

end Matrix
