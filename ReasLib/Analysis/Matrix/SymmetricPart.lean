/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.FrobeniusCoordinates
public import ReasLib.Analysis.Matrix.OrderedSpectrum
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Ring

/-! # Symmetric part in Frobenius coordinates -/

public section

namespace EuclideanSpace

open Matrix
open scoped Matrix.Norms.Frobenius

variable {ι : Type*} [Fintype ι]

/-- Read a square array as a matrix and project onto the symmetric subspace. -/
@[expose] noncomputable def symmetricMatrix (v : EuclideanSpace ℝ (ι × ι)) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (frobeniusEuclidean.symm v + (frobeniusEuclidean.symm v)ᵀ)

theorem symmetricMatrix_isSymm (v : EuclideanSpace ℝ (ι × ι)) : (symmetricMatrix v).IsSymm := by
  simp [symmetricMatrix, IsSymm, add_comm]

theorem symmetricMatrix_isHermitian (v : EuclideanSpace ℝ (ι × ι)) :
    (symmetricMatrix v).IsHermitian := by
  simpa [IsHermitian] using (symmetricMatrix_isSymm v).eq

theorem symmetricMatrix_frobeniusEuclidean {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    symmetricMatrix (frobeniusEuclidean A) = A := by
  rw [symmetricMatrix, LinearIsometryEquiv.symm_apply_apply, hA.eq, ← two_smul ℝ,
    smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]

theorem symmetricMatrix_smul (c : ℝ) (v : EuclideanSpace ℝ (ι × ι)) :
    symmetricMatrix (c • v) = c • symmetricMatrix v := by
  rw [symmetricMatrix, symmetricMatrix, map_smul, transpose_smul, ← smul_add, smul_comm]

theorem symmetricMatrix_conj (O M : Matrix ι ι ℝ) :
    symmetricMatrix (frobeniusEuclidean (Oᵀ * M * O)) =
      Oᵀ * symmetricMatrix (frobeniusEuclidean M) * O := by
  simp [symmetricMatrix, Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

/-- Pairing against symmetric matrices ignores the skew-symmetric part. -/
theorem inner_symmetricMatrix (v : EuclideanSpace ℝ (ι × ι)) (A : Matrix ι ι ℝ)
    (hA : A.IsHermitian) :
    inner ℝ v (frobeniusEuclidean A) =
      inner ℝ (frobeniusEuclidean (symmetricMatrix v)) (frobeniusEuclidean A) := by
  obtain ⟨B, rfl⟩ := frobeniusEuclidean.surjective v
  have ha : Aᵀ = A := by simpa using hA.eq
  have ht : (B * A).trace = (Bᵀ * A).trace := by
    rw [← trace_transpose (B * A), transpose_mul, ha, trace_mul_comm]
  rw [inner_frobeniusEuclidean_eq_trace, inner_frobeniusEuclidean_eq_trace,
    symmetricMatrix, LinearIsometryEquiv.symm_apply_apply, transpose_smul, transpose_add,
    transpose_transpose, Matrix.smul_mul, Matrix.add_mul, trace_smul, trace_add, ht, smul_eq_mul]
  ring

theorem symmetricMatrix_eigenvalues₀_conj [DecidableEq ι] (M O : Matrix ι ι ℝ)
    (hO : O * Oᵀ = 1) :
    (symmetricMatrix_isHermitian (frobeniusEuclidean (Oᵀ * M * O))).eigenvalues₀ =
      (symmetricMatrix_isHermitian (frobeniusEuclidean M)).eigenvalues₀ := by
  apply IsHermitian.eigenvalues₀_eq_of_charpoly_eq
  rw [symmetricMatrix_conj, charpoly_conj_of_mul_eq_one hO]

theorem symmetricMatrix_eigenvalues₀_diagonal {n : ℕ} (d : Fin n → ℝ) (hd : Antitone d) :
    (symmetricMatrix_isHermitian (frobeniusEuclidean (diagonal d))).eigenvalues₀ =
      fun j => d (Fin.cast (Fintype.card_fin n) j) := by
  rw [IsHermitian.eigenvalues₀_eq_of_charpoly_eq _ (isHermitian_diagonal d)
    (by rw [symmetricMatrix_frobeniusEuclidean (isSymm_diagonal d)])]
  exact eigenvalues₀_diagonal_of_antitone hd

end EuclideanSpace

end
