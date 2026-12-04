/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Analysis.Matrix.SymmetricDilation
public import ReasLib.Analysis.Matrix.SingularValues
public import ReasLib.Analysis.Matrix.Fan
public import ReasLib.Analysis.Matrix.SpectralConjugate
public import ReasLib.LinearAlgebra.Matrix.OrthogonalGroup
public import ReasLib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Von Neumann's trace inequality

The Frobenius pairing is bounded by the dot product of the ordered singular-value
vectors. Equality is equivalent to a simultaneous ordered singular value decomposition.
-/

noncomputable section

@[expose] public section

open Matrix
open scoped BigOperators Matrix

variable {m n : ℕ}

/-- Two real `m × n` matrices admit a simultaneous nonincreasing singular value decomposition if
they can be written with the same left and right orthogonal factors and with their singular-value
lists on the common rectangular diagonal. -/
def has_simultaneous_nonincreasing_singular_value_decomposition
    (X Y : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ U : Matrix.orthogonalGroup (Fin m) ℝ,
    ∃ V : Matrix.orthogonalGroup (Fin n) ℝ,
      X = (U : Matrix (Fin m) (Fin m) ℝ) * singular_value_diagonal_matrix X *
            ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ) ∧
        Y = (U : Matrix (Fin m) (Fin m) ℝ) * singular_value_diagonal_matrix Y *
            ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ)

/-- A simultaneous nonincreasing singular value decomposition forces the
trace pairing to equal the dot product of the singular-value vectors. -/
lemma trace_eq_dotProduct_of_simultaneous_svd
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (hXY : has_simultaneous_nonincreasing_singular_value_decomposition X Y) :
    Matrix.trace (Xᵀ * Y) =
      dotProduct (singular_value_function X) (singular_value_function Y) := by
  rcases hXY with ⟨U, V, hX, hY⟩
  let SX : Matrix (Fin m) (Fin n) ℝ := singular_value_diagonal_matrix X
  let SY : Matrix (Fin m) (Fin n) ℝ := singular_value_diagonal_matrix Y
  have hU :
      ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * (U : Matrix (Fin m) (Fin m) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (A := (U : Matrix (Fin m) (Fin m) ℝ)) (R := ℝ)).1 U.2
  have hV :
      ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ) * (V : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (A := (V : Matrix (Fin n) (Fin n) ℝ)) (R := ℝ)).1 V.2
  -- Substitute the common orthogonal factors and cycle the trace to cancel the outer conjugation.
  calc
    Matrix.trace (Xᵀ * Y)
      = Matrix.trace
          ((((V : Matrix (Fin n) (Fin n) ℝ) * SXᵀ * ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ)) *
              ((U : Matrix (Fin m) (Fin m) ℝ) * SY)) *
            ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ)) := by
          rw [hX, hY]
          simp [SX, SY, Matrix.transpose_mul]
          rw [← Matrix.mul_assoc
            (V : Matrix (Fin n) (Fin n) ℝ)
            ((singular_value_diagonal_matrix X)ᵀ)
            ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ)]
          rw [← Matrix.mul_assoc
            (((V : Matrix (Fin n) (Fin n) ℝ) * (singular_value_diagonal_matrix X)ᵀ *
                ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ)))
            (((U : Matrix (Fin m) (Fin m) ℝ) * singular_value_diagonal_matrix Y))
            ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ)]
    _ = Matrix.trace
          (((V : Matrix (Fin n) (Fin n) ℝ)ᵀ) *
            (((V : Matrix (Fin n) (Fin n) ℝ) * SXᵀ * ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ)) *
              ((U : Matrix (Fin m) (Fin m) ℝ) * SY))) := by
          simpa [Matrix.mul_assoc] using
            (Matrix.trace_mul_cycle
              (((V : Matrix (Fin n) (Fin n) ℝ) * SXᵀ * ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ)))
              ((U : Matrix (Fin m) (Fin m) ℝ) * SY)
              (((V : Matrix (Fin n) (Fin n) ℝ)ᵀ)))
    _ = Matrix.trace
          (SXᵀ * ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) *
            ((U : Matrix (Fin m) (Fin m) ℝ) * SY)) := by
          rw [show
              ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ) *
                  (((V : Matrix (Fin n) (Fin n) ℝ) * SXᵀ *
                      ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ)) *
                    ((U : Matrix (Fin m) (Fin m) ℝ) * SY))
                =
              (((((V : Matrix (Fin n) (Fin n) ℝ)ᵀ) *
                    (V : Matrix (Fin n) (Fin n) ℝ)) * SXᵀ) *
                  ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ)) *
                ((U : Matrix (Fin m) (Fin m) ℝ) * SY) by
                repeat rw [Matrix.mul_assoc]]
          simp [hV]
    _ = Matrix.trace (SXᵀ * SY) := by
          calc
            Matrix.trace
                (SXᵀ * ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) *
                  ((U : Matrix (Fin m) (Fin m) ℝ) * SY))
              = Matrix.trace
                  ((((U : Matrix (Fin m) (Fin m) ℝ) * SY) * SXᵀ) *
                    ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ)) := by
                    exact Matrix.trace_mul_cycle
                      SXᵀ
                      ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ)
                      ((U : Matrix (Fin m) (Fin m) ℝ) * SY)
            _ = Matrix.trace
                  (((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) *
                    (U : Matrix (Fin m) (Fin m) ℝ) * (SY * SXᵀ)) := by
                    simpa [Matrix.mul_assoc] using
                      (Matrix.trace_mul_cycle
                        (U : Matrix (Fin m) (Fin m) ℝ)
                        (SY * SXᵀ)
                        ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ))
            _ = Matrix.trace (SY * SXᵀ) := by
                    simp [hU]
            _ = Matrix.trace (SXᵀ * SY) := by
                    rw [Matrix.trace_mul_comm SY SXᵀ]
    _ = dotProduct (singular_value_function X) (singular_value_function Y) := by
          simpa [SX, SY] using trace_singular_value_diagonal_matrix_transpose_mul X Y

/-- Equality in Fan's inequality for the dilations yields a common
orthogonal diagonalization with the ordered dilation eigenvalue coordinates on the diagonal. -/
private lemma dilation_fan_equality_implies_common_ordered_diagonalization
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (hEq :
      Matrix.trace
          (((symmetric_dilation_symmetricMatrix X : symmetricMatrices (m + n)) :
              Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
            ((symmetric_dilation_symmetricMatrix Y : symmetricMatrices (m + n)) :
              Matrix (Fin (m + n)) (Fin (m + n)) ℝ)) =
        dotProduct
          (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X))
          (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix Y))) :
    ∃ Q : Matrix.orthogonalGroup (Fin (m + n)) ℝ,
      (symmetric_dilation X : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile X) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ) ∧
      (symmetric_dilation Y : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile Y) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ) := by
  let dX : symmetricMatrices (m + n) := symmetric_dilation_symmetricMatrix X
  let dY : symmetricMatrices (m + n) := symmetric_dilation_symmetricMatrix Y
  obtain ⟨σ, hσ⟩ := exists_eigenvalue_reindex_perm (n := m + n)
  have hEq' :
      Matrix.trace
          (((dX : symmetricMatrices (m + n)) : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
            ((dY : symmetricMatrices (m + n)) : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)) =
        dotProduct dX.property.isHermitian.eigenvalues dY.property.isHermitian.eigenvalues := by
    calc
      Matrix.trace
          (((dX : symmetricMatrices (m + n)) : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
            ((dY : symmetricMatrices (m + n)) : Matrix (Fin (m + n)) (Fin (m + n)) ℝ))
        = dotProduct (symmetric_eigenvalue_function dX) (symmetric_eigenvalue_function dY) := hEq
      _ = dotProduct (dX.property.isHermitian.eigenvalues) (dY.property.isHermitian.eigenvalues) := by
            rw [hσ dX, hσ dY]
            symm
            exact dotProduct_comp_perm σ
              (symmetric_eigenvalue_function dX) (symmetric_eigenvalue_function dY)
  rcases (fan_inequality_trace_eq_iff_exists_orthogonal_diagonalization dX dY).1 hEq' with
    ⟨V, hVx, hVy⟩
  let P : Matrix.orthogonalGroup (Fin (m + n)) ℝ := permutationOrthogonalMatrix σ
  refine ⟨V * P, ?_, ?_⟩
  · -- Conjugate the theorem-coordinate diagonalization by the fixed permutation to move from
    -- `eigenvalues` to the ordered `symmetric_eigenvalue_function`, then rewrite by the profile.
    calc
      (symmetric_dilation X : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
        = (V : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
            Matrix.diagonal dX.property.isHermitian.eigenvalues *
            ((V : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ) := by
              simpa [dX] using! hVx
      _ = (V : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
            (((P : Matrix.orthogonalGroup (Fin (m + n)) ℝ) : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
              Matrix.diagonal (symmetric_eigenvalue_function dX) *
              (((P : Matrix (Fin (m + n)) (Fin (m + n)) ℝ))ᵀ)) *
            ((V : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ) := by
              rw [hσ dX, diagonal_comp_perm_eq_orthogonal_conjugate σ
                (symmetric_eigenvalue_function dX)]
      _ = ((V * P : Matrix.orthogonalGroup (Fin (m + n)) ℝ) :
            Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
            Matrix.diagonal (symmetric_eigenvalue_function dX) *
            ((((V * P : Matrix.orthogonalGroup (Fin (m + n)) ℝ) :
                Matrix (Fin (m + n)) (Fin (m + n)) ℝ))ᵀ) := by
              simp [P, Matrix.mul_assoc, Matrix.transpose_mul]
      _ = ((V * P : Matrix.orthogonalGroup (Fin (m + n)) ℝ) :
            Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
            Matrix.diagonal (signed_singular_value_profile X) *
            ((((V * P : Matrix.orthogonalGroup (Fin (m + n)) ℝ) :
                Matrix (Fin (m + n)) (Fin (m + n)) ℝ))ᵀ) := by
              rw [symmetric_dilation_spectrum_eq_signed_singular_value_profile X]
  · -- The same fixed permutation transport works for the second dilation.
    calc
      (symmetric_dilation Y : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
        = (V : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
            Matrix.diagonal dY.property.isHermitian.eigenvalues *
            ((V : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ) := by
              simpa [dY] using! hVy
      _ = (V : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
            (((P : Matrix.orthogonalGroup (Fin (m + n)) ℝ) : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
              Matrix.diagonal (symmetric_eigenvalue_function dY) *
              (((P : Matrix (Fin (m + n)) (Fin (m + n)) ℝ))ᵀ)) *
            ((V : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ) := by
              rw [hσ dY, diagonal_comp_perm_eq_orthogonal_conjugate σ
                (symmetric_eigenvalue_function dY)]
      _ = ((V * P : Matrix.orthogonalGroup (Fin (m + n)) ℝ) :
            Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
            Matrix.diagonal (symmetric_eigenvalue_function dY) *
            ((((V * P : Matrix.orthogonalGroup (Fin (m + n)) ℝ) :
                Matrix (Fin (m + n)) (Fin (m + n)) ℝ))ᵀ) := by
              simp [P, Matrix.mul_assoc, Matrix.transpose_mul]
      _ = ((V * P : Matrix.orthogonalGroup (Fin (m + n)) ℝ) :
            Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
            Matrix.diagonal (signed_singular_value_profile Y) *
            ((((V * P : Matrix.orthogonalGroup (Fin (m + n)) ℝ) :
                Matrix (Fin (m + n)) (Fin (m + n)) ℝ))ᵀ) := by
              rw [symmetric_dilation_spectrum_eq_signed_singular_value_profile Y]

/-- A common ordered diagonalization of the two symmetric dilations forces
the dilations to commute. -/
private lemma common_ordered_dilation_diagonalization_commute
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix.orthogonalGroup (Fin (m + n)) ℝ)
    (hQX :
      (symmetric_dilation X : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile X) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (hQY :
      (symmetric_dilation Y : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile Y) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ)) :
    symmetric_dilation X * symmetric_dilation Y =
      symmetric_dilation Y * symmetric_dilation X := by
  let DX : Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
    Matrix.diagonal (signed_singular_value_profile X)
  let DY : Matrix (Fin (m + n)) (Fin (m + n)) ℝ :=
    Matrix.diagonal (signed_singular_value_profile Y)
  have hQQ :
      ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ) *
          (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (A := (Q :
        Matrix (Fin (m + n)) (Fin (m + n)) ℝ)) (R := ℝ)).1 Q.2
  have hdiagComm : DX * DY = DY * DX := by
    -- Diagonal matrices commute because their diagonal entries commute pointwise.
    calc
      DX * DY =
          Matrix.diagonal
            (fun i : Fin (m + n) ↦
              signed_singular_value_profile X i * signed_singular_value_profile Y i) := by
            simpa [DX, DY] using
              Matrix.diagonal_mul_diagonal
                (signed_singular_value_profile X) (signed_singular_value_profile Y)
      _ = Matrix.diagonal
            (fun i : Fin (m + n) ↦
              signed_singular_value_profile Y i * signed_singular_value_profile X i) := by
            simp [mul_comm]
      _ = DY * DX := by
            simpa [DX, DY] using
              (Matrix.diagonal_mul_diagonal
                (signed_singular_value_profile Y) (signed_singular_value_profile X)).symm
  have hleft :
      ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) * DX * (Q : Matrix (Fin (m + n))
          (Fin (m + n)) ℝ)ᵀ) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) * DY *
            (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) * (DX * DY) *
          (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ := by
    -- Cancel the middle orthogonal pair and expose the commuting diagonal core.
    calc
      ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) * DX * (Q : Matrix (Fin (m + n))
          (Fin (m + n)) ℝ)ᵀ) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) * DY *
            (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ)
        = (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
            (DX * (((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ) *
              (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)) * DY) *
            (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ := by
              simp [Matrix.mul_assoc]
      _ = (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) * (DX * DY) *
            (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ := by
              rw [hQQ]
              simp [Matrix.mul_assoc]
  have hright :
      ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) * DY * (Q : Matrix (Fin (m + n))
          (Fin (m + n)) ℝ)ᵀ) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) * DX *
            (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) * (DY * DX) *
          (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ := by
    -- The same cancellation works after swapping the two diagonal factors.
    calc
      ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) * DY * (Q : Matrix (Fin (m + n))
          (Fin (m + n)) ℝ)ᵀ) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) * DX *
            (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ)
        = (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
            (DY * (((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ) *
              (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)) * DX) *
            (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ := by
              simp [Matrix.mul_assoc]
      _ = (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) * (DY * DX) *
            (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ := by
              rw [hQQ]
              simp [Matrix.mul_assoc]
  -- Rewrite both dilations in the common ordered diagonal basis and commute the diagonal core.
  calc
    symmetric_dilation X * symmetric_dilation Y
      = ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          DX *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ)) *
        ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          DY *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ)) := by
            rw [hQX, hQY]
    _ = (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) * (DX * DY) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ) := hleft
    _ = (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) * (DY * DX) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ) := by
            rw [hdiagComm]
    _ = ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          DY *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ)) *
        ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          DX *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ)) := hright.symm
    _ = symmetric_dilation Y * symmetric_dilation X := by
            rw [hQX, hQY]

/-- Each positive-head column of a common ordered diagonalization of the
two symmetric dilations yields common left/right singular-vector equations for `X` and `Y`. -/
private lemma head_dilation_column_common_singular_vector_equations
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix.orthogonalGroup (Fin (m + n)) ℝ)
    (hQX :
      (symmetric_dilation X : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile X) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (hQY :
      (symmetric_dilation Y : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile Y) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (i : Fin (min m n)) :
    let j : Fin (m + n) := ⟨i.1, by
      omega⟩
    let q : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col j
    let u : Fin m → ℝ := fun r ↦ q (finSumFinEquiv (Sum.inl r))
    let v : Fin n → ℝ := fun c ↦ q (finSumFinEquiv (Sum.inr c))
    X.mulVec v = singular_value_function X i • u ∧
      Xᵀ.mulVec u = singular_value_function X i • v ∧
      Y.mulVec v = singular_value_function Y i • u ∧
      Yᵀ.mulVec u = singular_value_function Y i • v := by
  dsimp
  let j : Fin (m + n) := ⟨i.1, by
    omega⟩
  let q : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col j
  let u : Fin m → ℝ := fun r ↦ q (finSumFinEquiv (Sum.inl r))
  let v : Fin n → ℝ := fun c ↦ q (finSumFinEquiv (Sum.inr c))
  have hQQ :
      ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ) *
          (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (A := (Q :
        Matrix (Fin (m + n)) (Fin (m + n)) ℝ)) (R := ℝ)).1 Q.2
  have hAQX :
      symmetric_dilation X * (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile X) := by
    -- Cancel the right orthogonal factor in the common diagonal model for `X`.
    calc
      symmetric_dilation X * (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
        = ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
            Matrix.diagonal (signed_singular_value_profile X) *
            ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ)) *
            (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) := by
              rw [hQX]
      _ = (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
            Matrix.diagonal (signed_singular_value_profile X) := by
              rw [show
                  (((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
                      Matrix.diagonal (signed_singular_value_profile X) *
                      ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ)) *
                      (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)) =
                    (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
                      (Matrix.diagonal (signed_singular_value_profile X) *
                        (((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ) *
                          (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ))) by
                    simp [Matrix.mul_assoc]]
              rw [hQQ]
              simp [Matrix.mul_assoc]
  have hAQY :
      symmetric_dilation Y * (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile Y) := by
    -- The same cancellation exposes the diagonal eigenvalue action for `Y`.
    calc
      symmetric_dilation Y * (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
        = ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
            Matrix.diagonal (signed_singular_value_profile Y) *
            ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ)) *
            (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) := by
              rw [hQY]
      _ = (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
            Matrix.diagonal (signed_singular_value_profile Y) := by
              rw [show
                  (((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
                      Matrix.diagonal (signed_singular_value_profile Y) *
                      ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ)) *
                      (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)) =
                    (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
                      (Matrix.diagonal (signed_singular_value_profile Y) *
                        (((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ) *
                          (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ))) by
                    simp [Matrix.mul_assoc]]
              rw [hQQ]
              simp [Matrix.mul_assoc]
  have hq :
      q = fun a ↦ Sum.elim u v (finSumFinEquiv.symm a) := by
    -- The chosen column of `Q` splits into its top and bottom blocks on the sum index set.
    ext a
    cases ha : finSumFinEquiv.symm a with
    | inl r =>
        rw [← finSumFinEquiv.apply_symm_apply a, ha]
        simp [q, u, v, Matrix.col]
    | inr c =>
        rw [← finSumFinEquiv.apply_symm_apply a, ha]
        simp [q, u, v, Matrix.col]
  have hcolX :
      symmetric_dilation X *ᵥ q = singular_value_function X i • q := by
    -- Apply the diagonalized matrix identity to the `j`-th basis vector and collapse the diagonal
    -- action to the `j`-th scalar.
    have hcol :=
      congrArg
        (fun M : Matrix (Fin (m + n)) (Fin (m + n)) ℝ ↦ M *ᵥ Pi.single j 1)
        hAQX
    have hprofile :
        signed_singular_value_profile X j = singular_value_function X i := by
      simpa [j] using
        signed_singular_value_profile_head (m := m) (n := n) X j (by simpa [j] using i.2)
    have hdiag :
        Matrix.diagonal (signed_singular_value_profile X) *ᵥ Pi.single j 1 =
          Pi.single j (singular_value_function X i) := by
      simpa [hprofile] using
        (Matrix.diagonal_mulVec_single (signed_singular_value_profile X) j (1 : ℝ))
    calc
      symmetric_dilation X *ᵥ q
        = ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
            Matrix.diagonal (signed_singular_value_profile X)) *ᵥ Pi.single j 1 := by
              simpa [q, Matrix.mulVec_single_one] using! hcol
      _ = (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *ᵥ
            (Matrix.diagonal (signed_singular_value_profile X) *ᵥ Pi.single j 1) := by
              rw [Matrix.mulVec_mulVec]
      _ = (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *ᵥ
            Pi.single j (singular_value_function X i) := by
              rw [hdiag]
      _ = singular_value_function X i • q := by
              simpa [q] using
                (Matrix.mulVec_single
                  (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
                  j
                  (singular_value_function X i))
  have hcolY :
      symmetric_dilation Y *ᵥ q = singular_value_function Y i • q := by
    -- The same basis-vector evaluation gives the common eigenvector equation for `Y`.
    have hcol :=
      congrArg
        (fun M : Matrix (Fin (m + n)) (Fin (m + n)) ℝ ↦ M *ᵥ Pi.single j 1)
        hAQY
    have hprofile :
        signed_singular_value_profile Y j = singular_value_function Y i := by
      simpa [j] using
        signed_singular_value_profile_head (m := m) (n := n) Y j (by simpa [j] using i.2)
    have hdiag :
        Matrix.diagonal (signed_singular_value_profile Y) *ᵥ Pi.single j 1 =
          Pi.single j (singular_value_function Y i) := by
      simpa [hprofile] using
        (Matrix.diagonal_mulVec_single (signed_singular_value_profile Y) j (1 : ℝ))
    calc
      symmetric_dilation Y *ᵥ q
        = ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
            Matrix.diagonal (signed_singular_value_profile Y)) *ᵥ Pi.single j 1 := by
              simpa [q, Matrix.mulVec_single_one] using! hcol
      _ = (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *ᵥ
            (Matrix.diagonal (signed_singular_value_profile Y) *ᵥ Pi.single j 1) := by
              rw [Matrix.mulVec_mulVec]
      _ = (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *ᵥ
            Pi.single j (singular_value_function Y i) := by
              rw [hdiag]
      _ = singular_value_function Y i • q := by
              simpa [q] using
                (Matrix.mulVec_single
                  (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
                  j
                  (singular_value_function Y i))
  have hcolXsum :
      block_symmetric_dilation X *ᵥ Sum.elim u v =
        singular_value_function X i • Sum.elim u v := by
    -- Reindex the column eigenvector equation from `Fin (m + n)` back to the block coordinates.
    ext a
    change
      (fun j : Fin m ⊕ Fin n ↦ block_symmetric_dilation X a j) ⬝ᵥ Sum.elim u v =
        (singular_value_function X i • Sum.elim u v) a
    have h := congrFun hcolX (finSumFinEquiv a)
    rw [hq] at h
    simp [symmetric_dilation, Matrix.mulVec, Matrix.reindex_apply] at h
    have hdot :
        ((fun j : Fin (m + n) ↦ block_symmetric_dilation X a (finSumFinEquiv.symm j)) ⬝ᵥ
            fun b ↦ (u ⊕ᵥ v) (finSumFinEquiv.symm b)) =
          (fun j : Fin m ⊕ Fin n ↦ block_symmetric_dilation X a j) ⬝ᵥ Sum.elim u v := by
      simpa [Function.comp_def] using
        (dotProduct_comp_equiv_symm
          (u := fun j : Fin (m + n) ↦ block_symmetric_dilation X a (finSumFinEquiv.symm j))
          (x := Sum.elim u v)
          finSumFinEquiv)
    rw [hdot] at h
    simpa [dotProduct] using h
  have hcolYsum :
      block_symmetric_dilation Y *ᵥ Sum.elim u v =
        singular_value_function Y i • Sum.elim u v := by
    -- The same reindexing gives the common block eigenvector equation for `Y`.
    ext a
    change
      (fun j : Fin m ⊕ Fin n ↦ block_symmetric_dilation Y a j) ⬝ᵥ Sum.elim u v =
        (singular_value_function Y i • Sum.elim u v) a
    have h := congrFun hcolY (finSumFinEquiv a)
    rw [hq] at h
    simp [symmetric_dilation, Matrix.mulVec, Matrix.reindex_apply] at h
    have hdot :
        ((fun j : Fin (m + n) ↦ block_symmetric_dilation Y a (finSumFinEquiv.symm j)) ⬝ᵥ
            fun b ↦ (u ⊕ᵥ v) (finSumFinEquiv.symm b)) =
          (fun j : Fin m ⊕ Fin n ↦ block_symmetric_dilation Y a j) ⬝ᵥ Sum.elim u v := by
      simpa [Function.comp_def] using
        (dotProduct_comp_equiv_symm
          (u := fun j : Fin (m + n) ↦ block_symmetric_dilation Y a (finSumFinEquiv.symm j))
          (x := Sum.elim u v)
          finSumFinEquiv)
    rw [hdot] at h
    simpa [dotProduct] using h
  constructor
  · -- Read the `Sum.inl` block of the `j`-th column eigenvector equation for `X`.
    ext r
    have hsplit :
        Sum.elim (X.mulVec v) (Xᵀ.mulVec u) =
          singular_value_function X i • Sum.elim u v := by
      rw [← block_symmetric_dilation_mulVec_split (m := m) (n := n) X u v]
      exact hcolXsum
    simpa using! congrFun hsplit (Sum.inl r)
  · constructor
    · -- Read the `Sum.inr` block of the same column equation for `X`.
      ext c
      have hsplit :
          Sum.elim (X.mulVec v) (Xᵀ.mulVec u) =
            singular_value_function X i • Sum.elim u v := by
        rw [← block_symmetric_dilation_mulVec_split (m := m) (n := n) X u v]
        exact hcolXsum
      simpa using! congrFun hsplit (Sum.inr c)
    · constructor
      · -- The identical head-column argument gives the singular-vector equation for `Y`.
        ext r
        have hsplit :
            Sum.elim (Y.mulVec v) (Yᵀ.mulVec u) =
              singular_value_function Y i • Sum.elim u v := by
          rw [← block_symmetric_dilation_mulVec_split (m := m) (n := n) Y u v]
          exact hcolYsum
        simpa using! congrFun hsplit (Sum.inl r)
      · -- The bottom block of the common column closes the transpose equation for `Y`.
        ext c
        have hsplit :
            Sum.elim (Y.mulVec v) (Yᵀ.mulVec u) =
              singular_value_function Y i • Sum.elim u v := by
          rw [← block_symmetric_dilation_mulVec_split (m := m) (n := n) Y u v]
          exact hcolYsum
        simpa using! congrFun hsplit (Sum.inr c)

/-- Flipping the bottom block of a positive-head common dilation column
produces the companion column on which both block dilations act by the negative singular values. -/
private lemma head_dilation_column_block_sign_companion_equations
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix.orthogonalGroup (Fin (m + n)) ℝ)
    (hQX :
      (symmetric_dilation X : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile X) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (hQY :
      (symmetric_dilation Y : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile Y) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (i : Fin (min m n)) :
    let j : Fin (m + n) := ⟨i.1, by
      omega⟩
    let q : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col j
    let u : Fin m → ℝ := fun r ↦ q (finSumFinEquiv (Sum.inl r))
    let v : Fin n → ℝ := fun c ↦ q (finSumFinEquiv (Sum.inr c))
    block_symmetric_dilation X *ᵥ Sum.elim u (-v) =
        -singular_value_function X i • Sum.elim u (-v) ∧
      block_symmetric_dilation Y *ᵥ Sum.elim u (-v) =
        -singular_value_function Y i • Sum.elim u (-v) := by
  dsimp
  let j : Fin (m + n) := ⟨i.1, by
    omega⟩
  let q : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col j
  let u : Fin m → ℝ := fun r ↦ q (finSumFinEquiv (Sum.inl r))
  let v : Fin n → ℝ := fun c ↦ q (finSumFinEquiv (Sum.inr c))
  rcases
      head_dilation_column_common_singular_vector_equations
        (m := m) (n := n) X Y Q hQX hQY i with
    ⟨hXuv, hXtu, hYuv, hYtu⟩
  constructor
  · -- The companion vector uses the same top block and the negated bottom block, so the block
    -- dilation equations pick up the opposite eigenvalue.
    change
      block_symmetric_dilation X *ᵥ Sum.elim u (fun c ↦ -v c) =
        -singular_value_function X i • Sum.elim u (fun c ↦ -v c)
    rw [block_symmetric_dilation_mulVec_split (m := m) (n := n) X u (fun c ↦ -v c)]
    ext a
    cases a with
    | inl r =>
        have hneg := congrArg Neg.neg (congrFun hXuv r)
        simpa [Matrix.mulVec, dotProduct, Pi.neg_apply] using! hneg
    | inr c =>
        simpa using! congrFun hXtu c
  · -- The identical sign flip works for the second block dilation as well.
    change
      block_symmetric_dilation Y *ᵥ Sum.elim u (fun c ↦ -v c) =
        -singular_value_function Y i • Sum.elim u (fun c ↦ -v c)
    rw [block_symmetric_dilation_mulVec_split (m := m) (n := n) Y u (fun c ↦ -v c)]
    ext a
    cases a with
    | inl r =>
        have hneg := congrArg Neg.neg (congrFun hYuv r)
        simpa [Matrix.mulVec, dotProduct, Pi.neg_apply] using! hneg
    | inr c =>
        simpa using! congrFun hYtu c

/-- Different columns of an orthogonal matrix have the expected
Kronecker-delta dot products. -/
private lemma orthogonalGroup_col_dotProduct_eq_ite {k : ℕ}
    (Q : Matrix.orthogonalGroup (Fin k) ℝ) (i j : Fin k) :
    dotProduct ((Q : Matrix (Fin k) (Fin k) ℝ).col i) ((Q : Matrix (Fin k) (Fin k) ℝ).col j) =
      if i = j then 1 else 0 := by
  -- Read the `(i,j)` entry of `Qᵀ Q = I` as the dot product of the `i`-th and `j`-th columns.
  have hQQ :
      ((Q : Matrix (Fin k) (Fin k) ℝ)ᵀ) * (Q : Matrix (Fin k) (Fin k) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (A := (Q : Matrix (Fin k) (Fin k) ℝ)) (R := ℝ)).1 Q.2
  have hentry :
      ((((Q : Matrix (Fin k) (Fin k) ℝ)ᵀ) * (Q : Matrix (Fin k) (Fin k) ℝ)) i j) =
        (1 : Matrix (Fin k) (Fin k) ℝ) i j := by
    simpa using congrFun (congrFun hQQ i) j
  simpa [Matrix.mul_apply, Matrix.col, dotProduct] using! hentry

/-- Each positive-head column of the common dilation basis is an
eigenvector of both block symmetric dilations, with the corresponding singular values as
eigenvalues. -/
private lemma head_dilation_column_block_eigenvector_equations
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix.orthogonalGroup (Fin (m + n)) ℝ)
    (hQX :
      (symmetric_dilation X : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile X) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (hQY :
      (symmetric_dilation Y : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile Y) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (i : Fin (min m n)) :
    let j : Fin (m + n) := ⟨i.1, by
      omega⟩
    let q : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col j
    let u : Fin m → ℝ := fun r ↦ q (finSumFinEquiv (Sum.inl r))
    let v : Fin n → ℝ := fun c ↦ q (finSumFinEquiv (Sum.inr c))
    block_symmetric_dilation X *ᵥ Sum.elim u v =
        singular_value_function X i • Sum.elim u v ∧
      block_symmetric_dilation Y *ᵥ Sum.elim u v =
        singular_value_function Y i • Sum.elim u v := by
  dsimp
  let j : Fin (m + n) := ⟨i.1, by
    omega⟩
  let q : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col j
  let u : Fin m → ℝ := fun r ↦ q (finSumFinEquiv (Sum.inl r))
  let v : Fin n → ℝ := fun c ↦ q (finSumFinEquiv (Sum.inr c))
  rcases
      head_dilation_column_common_singular_vector_equations
        (m := m) (n := n) X Y Q hQX hQY i with
    ⟨hXuv, hXtu, hYuv, hYtu⟩
  constructor
  · -- Reassemble the top and bottom block equations into the block-dilation eigenvector identity.
    calc
      block_symmetric_dilation X *ᵥ Sum.elim u v = Sum.elim (X.mulVec v) (Xᵀ.mulVec u) := by
        exact block_symmetric_dilation_mulVec_split (m := m) (n := n) X u v
      _ = singular_value_function X i • Sum.elim u v := by
        ext a
        cases a with
        | inl r =>
            simpa using! congrFun hXuv r
        | inr c =>
            simpa using! congrFun hXtu c
  · -- The same block reassembly yields the common eigenvector identity for `Y`.
    calc
      block_symmetric_dilation Y *ᵥ Sum.elim u v = Sum.elim (Y.mulVec v) (Yᵀ.mulVec u) := by
        exact block_symmetric_dilation_mulVec_split (m := m) (n := n) Y u v
      _ = singular_value_function Y i • Sum.elim u v := by
        ext a
        cases a with
        | inl r =>
            simpa using! congrFun hYuv r
        | inr c =>
            simpa using! congrFun hYtu c

/-- Splitting two positive-head columns of the common dilation basis into
their top and bottom blocks decomposes the column dot product into the sum of the block
dot products. -/
private lemma head_dilation_column_block_dotProduct_add_eq_ite
    (Q : Matrix.orthogonalGroup (Fin (m + n)) ℝ)
    (i j : Fin (min m n)) :
    let ji : Fin (m + n) := ⟨i.1, by
      omega⟩
    let jj : Fin (m + n) := ⟨j.1, by
      omega⟩
    let qi : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col ji
    let qj : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col jj
    let ui : Fin m → ℝ := fun r ↦ qi (finSumFinEquiv (Sum.inl r))
    let vi : Fin n → ℝ := fun c ↦ qi (finSumFinEquiv (Sum.inr c))
    let uj : Fin m → ℝ := fun r ↦ qj (finSumFinEquiv (Sum.inl r))
    let vj : Fin n → ℝ := fun c ↦ qj (finSumFinEquiv (Sum.inr c))
    dotProduct ui uj + dotProduct vi vj = if i = j then 1 else 0 := by
  dsimp
  let ji : Fin (m + n) := ⟨i.1, by
    omega⟩
  let jj : Fin (m + n) := ⟨j.1, by
    omega⟩
  let qi : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col ji
  let qj : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col jj
  let ui : Fin m → ℝ := fun r ↦ qi (finSumFinEquiv (Sum.inl r))
  let vi : Fin n → ℝ := fun c ↦ qi (finSumFinEquiv (Sum.inr c))
  let uj : Fin m → ℝ := fun r ↦ qj (finSumFinEquiv (Sum.inl r))
  let vj : Fin n → ℝ := fun c ↦ qj (finSumFinEquiv (Sum.inr c))
  have hcol :
      dotProduct qi qj = if ji = jj then 1 else 0 :=
    orthogonalGroup_col_dotProduct_eq_ite (Q := Q) ji jj
  have hsplit :
      dotProduct qi qj = dotProduct ui uj + dotProduct vi vj := by
    -- Reindex the column dot product back to the block coordinates and then split the sum type.
    have hqj :
        qj = (Sum.elim uj vj) ∘ finSumFinEquiv.symm := by
      ext x
      cases h : finSumFinEquiv.symm x with
      | inl r =>
          have hx : x = finSumFinEquiv (Sum.inl r) := by
            simpa using congrArg finSumFinEquiv h
          simp [qj, uj, vj, hx]
      | inr c =>
          have hx : x = finSumFinEquiv (Sum.inr c) := by
            simpa using congrArg finSumFinEquiv h
          simp [qj, uj, vj, hx]
    have hqi :
        qi ∘ finSumFinEquiv = Sum.elim ui vi := by
      ext x
      cases x with
      | inl r =>
          simp [qi, ui, vi]
      | inr c =>
          simp [qi, ui, vi]
    calc
      dotProduct qi qj = dotProduct qi ((Sum.elim uj vj) ∘ finSumFinEquiv.symm) := by
        rw [hqj]
      _ = dotProduct (qi ∘ finSumFinEquiv) (Sum.elim uj vj) := by
        simpa [qi, ui, vi, Function.comp_def] using
          (dotProduct_comp_equiv_symm
            (u := qi) (x := Sum.elim uj vj) finSumFinEquiv)
      _ = dotProduct (Sum.elim ui vi) (Sum.elim uj vj) := by
        rw [hqi]
      _ = dotProduct ui uj + dotProduct vi vj := by
        simp [dotProduct]
  calc
    dotProduct ui uj + dotProduct vi vj = dotProduct qi qj := hsplit.symm
    _ = if ji = jj then 1 else 0 := hcol
    _ = if i = j then 1 else 0 := by
      by_cases hij : i = j
      · subst hij
        simp [ji, jj]
      · have hji : ji ≠ jj := by
          intro h
          apply hij
          ext
          simpa [ji, jj] using congrArg Fin.val h
        simp [hij, hji]

/-- Eigenvectors of a real symmetric matrix with different eigenvalues are
orthogonal in the Euclidean dot product. -/
private lemma dotProduct_eq_zero_of_isSymm_mulVec_eq_smul_of_ne
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsSymm)
    (x y : ι → ℝ) {a b : ℝ}
    (hx : A *ᵥ x = a • x) (hy : A *ᵥ y = b • y) (hab : a ≠ b) :
    dotProduct x y = 0 := by
  have hxy : a * dotProduct x y = b * dotProduct x y := by
    -- Move the symmetric matrix across the dot product and compare the two eigenvalue scalars.
    calc
      a * dotProduct x y = dotProduct (a • x) y := by
            simp
      _ = dotProduct (A *ᵥ x) y := by
            rw [hx]
      _ = dotProduct (Aᵀ *ᵥ x) y := by
            rw [show Aᵀ *ᵥ x = A *ᵥ x by
              simpa [Matrix.IsSymm] using congrArg (fun M ↦ M *ᵥ x) hA]
      _ = dotProduct x (A *ᵥ y) := by
            rw [Matrix.dotProduct_mulVec,
              ← Matrix.vecMul_transpose (A := Aᵀ) (x := x), Matrix.transpose_transpose]
      _ = dotProduct x (b • y) := by
            rw [hy]
      _ = b * dotProduct x y := by
            simp
  have hsub : (a - b) * dotProduct x y = 0 := by
    linarith
  by_cases hdot : dotProduct x y = 0
  · exact hdot
  · have hab0 : a - b = 0 := (mul_eq_zero.mp hsub).resolve_right hdot
    exact (hab (sub_eq_zero.mp hab0)).elim

/-- On active indices, a positive-head column is orthogonal to any
block-sign companion column, so the top and bottom block dot products agree. -/
private lemma active_head_dilation_column_block_dotProduct_sub_eq_zero
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix.orthogonalGroup (Fin (m + n)) ℝ)
    (hQX :
      (symmetric_dilation X : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile X) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (hQY :
      (symmetric_dilation Y : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile Y) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (i j : Fin (min m n))
    (hi : singular_value_function X i ≠ 0 ∨ singular_value_function Y i ≠ 0)
    (hj : singular_value_function X j ≠ 0 ∨ singular_value_function Y j ≠ 0) :
    let ji : Fin (m + n) := ⟨i.1, by
      omega⟩
    let jj : Fin (m + n) := ⟨j.1, by
      omega⟩
    let qi : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col ji
    let qj : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col jj
    let ui : Fin m → ℝ := fun r ↦ qi (finSumFinEquiv (Sum.inl r))
    let vi : Fin n → ℝ := fun c ↦ qi (finSumFinEquiv (Sum.inr c))
    let uj : Fin m → ℝ := fun r ↦ qj (finSumFinEquiv (Sum.inl r))
    let vj : Fin n → ℝ := fun c ↦ qj (finSumFinEquiv (Sum.inr c))
    dotProduct ui uj - dotProduct vi vj = 0 := by
  dsimp
  let ji : Fin (m + n) := ⟨i.1, by
    omega⟩
  let jj : Fin (m + n) := ⟨j.1, by
    omega⟩
  let qi : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col ji
  let qj : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col jj
  let ui : Fin m → ℝ := fun r ↦ qi (finSumFinEquiv (Sum.inl r))
  let vi : Fin n → ℝ := fun c ↦ qi (finSumFinEquiv (Sum.inr c))
  let uj : Fin m → ℝ := fun r ↦ qj (finSumFinEquiv (Sum.inl r))
  let vj : Fin n → ℝ := fun c ↦ qj (finSumFinEquiv (Sum.inr c))
  have hhead := head_dilation_column_block_eigenvector_equations
    (m := m) (n := n) X Y Q hQX hQY i
  have hcomp := head_dilation_column_block_sign_companion_equations
    (m := m) (n := n) X Y Q hQX hQY j
  have horthX :
      singular_value_function X i ≠ 0 ∨ singular_value_function X j ≠ 0 →
        dotProduct (Sum.elim ui vi) (Sum.elim uj (fun c ↦ -vj c)) = 0 := by
    intro hactiveX
    have hneX :
        singular_value_function X i ≠ -singular_value_function X j := by
      intro hneg
      have hXi_nonneg : 0 ≤ singular_value_function X i :=
        singular_value_function_nonneg X i
      have hXj_nonneg : 0 ≤ singular_value_function X j :=
        singular_value_function_nonneg X j
      rcases hactiveX with hXi | hXj
      · have hzero : singular_value_function X i = 0 := by
          linarith
        exact hXi hzero
      · have hzero : singular_value_function X j = 0 := by
          linarith
        exact hXj hzero
    exact
      dotProduct_eq_zero_of_isSymm_mulVec_eq_smul_of_ne
        (A := block_symmetric_dilation X)
        (hA := block_symmetric_dilation_isSymm X)
        (x := Sum.elim ui vi)
        (y := Sum.elim uj (fun c ↦ -vj c))
        (hx := hhead.1)
        (hy := hcomp.1)
        (hab := hneX)
  have horthY :
      singular_value_function Y i ≠ 0 ∨ singular_value_function Y j ≠ 0 →
        dotProduct (Sum.elim ui vi) (Sum.elim uj (fun c ↦ -vj c)) = 0 := by
    intro hactiveY
    have hneY :
        singular_value_function Y i ≠ -singular_value_function Y j := by
      intro hneg
      have hYi_nonneg : 0 ≤ singular_value_function Y i :=
        singular_value_function_nonneg Y i
      have hYj_nonneg : 0 ≤ singular_value_function Y j :=
        singular_value_function_nonneg Y j
      rcases hactiveY with hYi | hYj
      · have hzero : singular_value_function Y i = 0 := by
          linarith
        exact hYi hzero
      · have hzero : singular_value_function Y j = 0 := by
          linarith
        exact hYj hzero
    exact
      dotProduct_eq_zero_of_isSymm_mulVec_eq_smul_of_ne
        (A := block_symmetric_dilation Y)
        (hA := block_symmetric_dilation_isSymm Y)
        (x := Sum.elim ui vi)
        (y := Sum.elim uj (fun c ↦ -vj c))
        (hx := hhead.2)
        (hy := hcomp.2)
        (hab := hneY)
  have horth :
      dotProduct (Sum.elim ui vi) (Sum.elim uj (fun c ↦ -vj c)) = 0 := by
    by_cases hXi0 : singular_value_function X i = 0
    · by_cases hXj0 : singular_value_function X j = 0
      · have hYi : singular_value_function Y i ≠ 0 := by
          rcases hi with hXi' | hYi
          · exact (hXi' hXi0).elim
          · exact hYi
        have hYj : singular_value_function Y j ≠ 0 := by
          rcases hj with hXj' | hYj
          · exact (hXj' hXj0).elim
          · exact hYj
        exact horthY (Or.inl hYi)
      · exact horthX (Or.inr hXj0)
    · exact horthX (Or.inl hXi0)
  -- Reindex the orthogonality of the head/companion pair back to the block coordinates.
  simpa [dotProduct] using! horth

/-- On active indices, the top and bottom blocks of the positive-head
columns have the same dot products, and together they split the orthogonal-column delta. -/
private lemma active_head_dilation_column_block_dotProduct_eq_half_ite
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix.orthogonalGroup (Fin (m + n)) ℝ)
    (hQX :
      (symmetric_dilation X : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile X) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (hQY :
      (symmetric_dilation Y : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile Y) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (i j : Fin (min m n))
    (hi : singular_value_function X i ≠ 0 ∨ singular_value_function Y i ≠ 0)
    (hj : singular_value_function X j ≠ 0 ∨ singular_value_function Y j ≠ 0) :
    let ji : Fin (m + n) := ⟨i.1, by
      omega⟩
    let jj : Fin (m + n) := ⟨j.1, by
      omega⟩
    let qi : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col ji
    let qj : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col jj
    let ui : Fin m → ℝ := fun r ↦ qi (finSumFinEquiv (Sum.inl r))
    let vi : Fin n → ℝ := fun c ↦ qi (finSumFinEquiv (Sum.inr c))
    let uj : Fin m → ℝ := fun r ↦ qj (finSumFinEquiv (Sum.inl r))
    let vj : Fin n → ℝ := fun c ↦ qj (finSumFinEquiv (Sum.inr c))
    dotProduct ui uj = (if i = j then (1 : ℝ) / 2 else (0 : ℝ)) ∧
      dotProduct vi vj = (if i = j then (1 : ℝ) / 2 else (0 : ℝ)) := by
  dsimp
  let ji : Fin (m + n) := ⟨i.1, by
    omega⟩
  let jj : Fin (m + n) := ⟨j.1, by
    omega⟩
  let qi : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col ji
  let qj : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col jj
  let ui : Fin m → ℝ := fun r ↦ qi (finSumFinEquiv (Sum.inl r))
  let vi : Fin n → ℝ := fun c ↦ qi (finSumFinEquiv (Sum.inr c))
  let uj : Fin m → ℝ := fun r ↦ qj (finSumFinEquiv (Sum.inl r))
  let vj : Fin n → ℝ := fun c ↦ qj (finSumFinEquiv (Sum.inr c))
  have hadd :
      dotProduct ui uj + dotProduct vi vj = if i = j then 1 else 0 :=
    head_dilation_column_block_dotProduct_add_eq_ite (m := m) (n := n) Q i j
  have hsub :
      dotProduct ui uj - dotProduct vi vj = 0 :=
    active_head_dilation_column_block_dotProduct_sub_eq_zero
      (m := m) (n := n) X Y Q hQX hQY i j hi hj
  constructor
  · by_cases hij : i = j
    · subst hij
      have hadd' : dotProduct ui ui + dotProduct vi vi = 1 := by
        simpa using hadd
      have hsub' : dotProduct ui ui - dotProduct vi vi = 0 := by
        simpa using hsub
      have hhalf : dotProduct ui ui = (1 : ℝ) / 2 := by
        linarith
      simpa using! hhalf
    · have hadd' : dotProduct ui uj + dotProduct vi vj = 0 := by
        simpa [hij] using hadd
      have hsub' : dotProduct ui uj - dotProduct vi vj = 0 := by
        simpa using hsub
      have hzero : dotProduct ui uj = 0 := by
        linarith
      simpa [hij] using! hzero
  · by_cases hij : i = j
    · subst hij
      have hadd' : dotProduct ui ui + dotProduct vi vi = 1 := by
        simpa using hadd
      have hsub' : dotProduct ui ui - dotProduct vi vi = 0 := by
        simpa using hsub
      have hhalf : dotProduct vi vi = (1 : ℝ) / 2 := by
        linarith
      simpa using! hhalf
    · have hadd' : dotProduct ui uj + dotProduct vi vj = 0 := by
        simpa [hij] using hadd
      have hsub' : dotProduct ui uj - dotProduct vi vj = 0 := by
        simpa using hsub
      have hzero : dotProduct vi vj = 0 := by
        linarith
      simpa [hij] using! hzero

/-- The positive-head columns of a common ordered dilation basis satisfy
the common singular-vector equations directly in Euclidean-space form. -/
private lemma head_dilation_column_common_singular_vector_equations_euclidean
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix.orthogonalGroup (Fin (m + n)) ℝ)
    (hQX :
      (symmetric_dilation X : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile X) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (hQY :
      (symmetric_dilation Y : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile Y) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (i : Fin (min m n)) :
    let j : Fin (m + n) := ⟨i.1, by
      omega⟩
    let q : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col j
    let u : Fin m → ℝ := fun r ↦ q (finSumFinEquiv (Sum.inl r))
    let v : Fin n → ℝ := fun c ↦ q (finSumFinEquiv (Sum.inr c))
    Matrix.toEuclideanLin X (WithLp.toLp 2 v) =
        singular_value_function X i • WithLp.toLp 2 u ∧
      Matrix.toEuclideanLin Xᵀ (WithLp.toLp 2 u) =
        singular_value_function X i • WithLp.toLp 2 v ∧
      Matrix.toEuclideanLin Y (WithLp.toLp 2 v) =
        singular_value_function Y i • WithLp.toLp 2 u ∧
      Matrix.toEuclideanLin Yᵀ (WithLp.toLp 2 u) =
        singular_value_function Y i • WithLp.toLp 2 v := by
  dsimp
  let j : Fin (m + n) := ⟨i.1, by
    omega⟩
  let q : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col j
  let u : Fin m → ℝ := fun r ↦ q (finSumFinEquiv (Sum.inl r))
  let v : Fin n → ℝ := fun c ↦ q (finSumFinEquiv (Sum.inr c))
  rcases
      head_dilation_column_common_singular_vector_equations
        (m := m) (n := n) X Y Q hQX hQY i with
    ⟨hXuv, hXtu, hYuv, hYtu⟩
  constructor
  · -- Transport the matrix `mulVec` equation for `X` into Euclidean-space coordinates.
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      WithLp.toLp_smul, Matrix.col_apply, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right] using congrArg (WithLp.toLp 2) hXuv
  · constructor
    · -- The transpose equation for `X` is transported in the same way.
      simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        WithLp.toLp_smul, Matrix.col_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right] using congrArg (WithLp.toLp 2) hXtu
    · constructor
      · -- The common right singular directions satisfy the Euclidean-space equation for `Y`.
        simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
          WithLp.toLp_smul, Matrix.col_apply, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right] using congrArg (WithLp.toLp 2) hYuv
      · -- The transpose equation for `Y` closes the Euclidean-form package.
        simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
          WithLp.toLp_smul, Matrix.col_apply, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right] using congrArg (WithLp.toLp 2) hYtu

/-- Summing the squared norms of `Matrix.toEuclideanLin X` along any
orthonormal basis of the domain recovers the Frobenius square trace `Tr(Xᵀ X)`. -/
private lemma sum_sq_norm_toEuclideanLin_on_orthonormalBasis_eq_trace_transpose_mul
    (X : Matrix (Fin m) (Fin n) ℝ)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    (∑ j, ‖Matrix.toEuclideanLin X (b j)‖ ^ (2 : ℕ)) =
      Matrix.trace (Xᵀ * X) := by
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) := Matrix.toEuclideanLin X
  have htrace :
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (LinearMap.adjoint T ∘ₗ T) =
        ∑ j, ‖T (b j)‖ ^ (2 : ℕ) := by
    -- Rewrite the trace of `T†T` in the chosen orthonormal basis and collapse each summand to a
    -- squared norm by the adjoint identity.
    calc
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (LinearMap.adjoint T ∘ₗ T)
        = ∑ j, inner ℝ (b j) ((LinearMap.adjoint T ∘ₗ T) (b j)) := by
            simpa using
              LinearMap.trace_eq_sum_inner (LinearMap.adjoint T ∘ₗ T) b
      _ = ∑ j, ‖T (b j)‖ ^ (2 : ℕ) := by
            apply Finset.sum_congr rfl
            intro j hj
            simp [LinearMap.comp_apply, LinearMap.adjoint_inner_right, T, inner_self_eq_norm_sq]
  have hcomp :
      LinearMap.adjoint T ∘ₗ T = Matrix.toEuclideanLin (Xᵀ * X) := by
    -- Identify `T†T` with the Euclidean linear map attached to the Gram matrix `Xᵀ X`.
    rw [show LinearMap.adjoint T = Matrix.toEuclideanLin Xᵀ by
      simpa [T] using (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := X)).symm]
    ext v j
    simp [T, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  -- Transport the basis-trace computation back to the matrix trace of `Xᵀ X`.
  calc
    (∑ j, ‖Matrix.toEuclideanLin X (b j)‖ ^ (2 : ℕ))
      = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (LinearMap.adjoint T ∘ₗ T) := by
          symm
          simpa [T] using htrace
    _ = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
          (Matrix.toEuclideanLin (Xᵀ * X)) := by
          rw [hcomp]
    _ = Matrix.trace (Xᵀ * X) := by
          rw [LinearMap.trace_eq_matrix_trace ℝ ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis)]
          simp [Matrix.toEuclideanLin_eq_toLin_orthonormal]

/-- Scaling Euclidean coordinate vectors by `√2` doubles the underlying
dot product. -/
private lemma scaled_toLp_inner_eq_two_dotProduct {k : ℕ} (u v : Fin k → ℝ) :
    inner ℝ ((Real.sqrt 2 : ℝ) • WithLp.toLp 2 u) ((Real.sqrt 2 : ℝ) • WithLp.toLp 2 v) =
      2 * dotProduct u v := by
  -- Rewrite the Euclidean inner product in coordinates and then collapse the two `√2` factors.
  rw [inner_smul_left, inner_smul_right]
  have hsqrt : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hinner : inner ℝ (WithLp.toLp 2 u) (WithLp.toLp 2 v) = dotProduct u v := by
    simpa [dotProduct_comm] using (EuclideanSpace.inner_toLp_toLp u v)
  have hstar : (starRingEnd ℝ) (Real.sqrt 2) = Real.sqrt 2 := by
    simp
  rw [hinner, hstar]
  ring_nf
  rw [pow_two, hsqrt]
  ring

/-- After scaling by `√2`, the active top and bottom block families from
the common dilation basis have the Kronecker-delta inner products needed for orthonormality. -/
private lemma scaled_active_head_block_inner_eq_ite
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix.orthogonalGroup (Fin (m + n)) ℝ)
    (hQX :
      (symmetric_dilation X : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile X) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (hQY :
      (symmetric_dilation Y : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile Y) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (i j : Fin (min m n))
    (hi : singular_value_function X i ≠ 0 ∨ singular_value_function Y i ≠ 0)
    (hj : singular_value_function X j ≠ 0 ∨ singular_value_function Y j ≠ 0) :
    let ji : Fin (m + n) := ⟨i.1, by
      omega⟩
    let jj : Fin (m + n) := ⟨j.1, by
      omega⟩
    let qi : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col ji
    let qj : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col jj
    let ui : Fin m → ℝ := fun r ↦ qi (finSumFinEquiv (Sum.inl r))
    let vi : Fin n → ℝ := fun c ↦ qi (finSumFinEquiv (Sum.inr c))
    let uj : Fin m → ℝ := fun r ↦ qj (finSumFinEquiv (Sum.inl r))
    let vj : Fin n → ℝ := fun c ↦ qj (finSumFinEquiv (Sum.inr c))
    inner ℝ ((Real.sqrt 2 : ℝ) • WithLp.toLp 2 ui)
        ((Real.sqrt 2 : ℝ) • WithLp.toLp 2 uj) = (if i = j then 1 else 0) ∧
      inner ℝ ((Real.sqrt 2 : ℝ) • WithLp.toLp 2 vi)
        ((Real.sqrt 2 : ℝ) • WithLp.toLp 2 vj) = (if i = j then 1 else 0) := by
  dsimp
  let ji : Fin (m + n) := ⟨i.1, by
    omega⟩
  let jj : Fin (m + n) := ⟨j.1, by
    omega⟩
  let qi : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col ji
  let qj : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col jj
  let ui : Fin m → ℝ := fun r ↦ qi (finSumFinEquiv (Sum.inl r))
  let vi : Fin n → ℝ := fun c ↦ qi (finSumFinEquiv (Sum.inr c))
  let uj : Fin m → ℝ := fun r ↦ qj (finSumFinEquiv (Sum.inl r))
  let vj : Fin n → ℝ := fun c ↦ qj (finSumFinEquiv (Sum.inr c))
  rcases
      active_head_dilation_column_block_dotProduct_eq_half_ite
        (m := m) (n := n) X Y Q hQX hQY i j hi hj with
    ⟨hui, hvi⟩
  constructor
  · -- The active top blocks already have `1/2` Gram entries, so scaling by `√2` normalizes them.
    rw [scaled_toLp_inner_eq_two_dotProduct]
    change 2 * dotProduct ui uj = (if i = j then 1 else 0)
    by_cases hij : i = j
    · subst hij
      have hui' : dotProduct ui uj = (1 : ℝ) / 2 := by
        simpa [ui, uj] using! hui
      rw [ite_eq_left rfl]
      nlinarith [hui']
    · rw [ite_eq_right hij] at hui ⊢
      have hui' : dotProduct ui uj = 0 := by
        simpa [ui, uj] using! hui
      nlinarith [hui']
  · -- The same scaling argument upgrades the bottom-block Gram identities to orthonormal form.
    rw [scaled_toLp_inner_eq_two_dotProduct]
    change 2 * dotProduct vi vj = (if i = j then 1 else 0)
    by_cases hij : i = j
    · subst hij
      have hvi' : dotProduct vi vj = (1 : ℝ) / 2 := by
        simpa [vi, vj] using! hvi
      rw [ite_eq_left rfl]
      nlinarith [hvi']
    · rw [ite_eq_right hij] at hvi ⊢
      have hvi' : dotProduct vi vj = 0 := by
        simpa [vi, vj] using! hvi
      nlinarith [hvi']

/-- The active singular-value indices are those where at least one of the
two matrices has a nonzero singular value. -/
private def common_active_singular_index_set
    (X Y : Matrix (Fin m) (Fin n) ℝ) : Set (Fin (min m n)) :=
  {i | singular_value_function X i ≠ 0 ∨ singular_value_function Y i ≠ 0}

/-- After scaling by `√2`, the active left singular directions extracted
from the common dilation basis form an orthonormal family. -/
private lemma scaled_active_left_family_orthonormal
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix.orthogonalGroup (Fin (m + n)) ℝ)
    (hQX :
      (symmetric_dilation X : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile X) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (hQY :
      (symmetric_dilation Y : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile Y) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ)) :
    Orthonormal ℝ
      (fun i : common_active_singular_index_set X Y ↦
        (Real.sqrt 2 : ℝ) •
          WithLp.toLp 2
            (fun r ↦
              ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col
                ⟨i.1.1, by
                  omega⟩) (finSumFinEquiv (Sum.inl r)))) := by
  let u :
      common_active_singular_index_set X Y → EuclideanSpace ℝ (Fin m) :=
    fun i ↦
      (Real.sqrt 2 : ℝ) •
        WithLp.toLp 2
          (fun r ↦
            ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col
              ⟨i.1.1, by
                omega⟩) (finSumFinEquiv (Sum.inl r)))
  change Orthonormal ℝ u
  refine ⟨?_, ?_⟩
  · intro i
    -- Read the diagonal Gram identity for the scaled active left family as a norm computation.
    have hu :
        inner ℝ (u i) (u i) = 1 := by
      simpa [u] using
        (scaled_active_head_block_inner_eq_ite
          (m := m) (n := n) X Y Q hQX hQY i.1 i.1 i.2 i.2).1
    have hsq : ‖u i‖ ^ (2 : ℕ) = 1 := by
      simpa [real_inner_self_eq_norm_sq] using hu
    have hnonneg : 0 ≤ ‖u i‖ := norm_nonneg (u i)
    nlinarith
  · intro i j hij
    -- Off-diagonal Gram identities give orthogonality of distinct active left directions.
    have hij_val : i.1 ≠ j.1 := by
      intro hij'
      apply hij
      exact Subtype.ext hij'
    have hu :
        inner ℝ (u i) (u j) = 0 := by
      simpa [u, hij_val] using
        (scaled_active_head_block_inner_eq_ite
          (m := m) (n := n) X Y Q hQX hQY i.1 j.1 i.2 j.2).1
    simpa [u] using hu

/-- After scaling by `√2`, the active right singular directions extracted
from the common dilation basis form an orthonormal family. -/
private lemma scaled_active_right_family_orthonormal
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix.orthogonalGroup (Fin (m + n)) ℝ)
    (hQX :
      (symmetric_dilation X : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile X) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (hQY :
      (symmetric_dilation Y : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile Y) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ)) :
    Orthonormal ℝ
      (fun i : common_active_singular_index_set X Y ↦
        (Real.sqrt 2 : ℝ) •
          WithLp.toLp 2
            (fun c ↦
              ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col
                ⟨i.1.1, by
                  omega⟩) (finSumFinEquiv (Sum.inr c)))) := by
  let v :
      common_active_singular_index_set X Y → EuclideanSpace ℝ (Fin n) :=
    fun i ↦
      (Real.sqrt 2 : ℝ) •
        WithLp.toLp 2
          (fun c ↦
            ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col
              ⟨i.1.1, by
                omega⟩) (finSumFinEquiv (Sum.inr c)))
  change Orthonormal ℝ v
  refine ⟨?_, ?_⟩
  · intro i
    -- The diagonal Gram identity also normalizes each active right direction.
    have hv :
        inner ℝ (v i) (v i) = 1 := by
      simpa [v] using
        (scaled_active_head_block_inner_eq_ite
          (m := m) (n := n) X Y Q hQX hQY i.1 i.1 i.2 i.2).2
    have hsq : ‖v i‖ ^ (2 : ℕ) = 1 := by
      simpa [real_inner_self_eq_norm_sq] using hv
    have hnonneg : 0 ≤ ‖v i‖ := norm_nonneg (v i)
    nlinarith
  · intro i j hij
    -- Distinct active right directions are orthogonal by the off-diagonal block formula.
    have hij_val : i.1 ≠ j.1 := by
      intro hij'
      apply hij
      exact Subtype.ext hij'
    have hv :
        inner ℝ (v i) (v j) = 0 := by
      simpa [v, hij_val] using
        (scaled_active_head_block_inner_eq_ite
          (m := m) (n := n) X Y Q hQX hQY i.1 j.1 i.2 j.2).2
    simpa [v] using hv

/-- Inactive head columns and their sign companions lie in the joint
zero-eigenspaces of both block symmetric dilations. -/
private lemma inactive_head_columns_are_joint_zero_eigenvectors
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix.orthogonalGroup (Fin (m + n)) ℝ)
    (hQX :
      (symmetric_dilation X : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile X) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (hQY :
      (symmetric_dilation Y : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile Y) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (i : Fin (min m n))
    (hXi : singular_value_function X i = 0)
    (hYi : singular_value_function Y i = 0) :
    let j : Fin (m + n) := ⟨i.1, by
      omega⟩
    let q : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col j
    let u : Fin m → ℝ := fun r ↦ q (finSumFinEquiv (Sum.inl r))
    let v : Fin n → ℝ := fun c ↦ q (finSumFinEquiv (Sum.inr c))
    block_symmetric_dilation X *ᵥ Sum.elim u v = 0 ∧
      block_symmetric_dilation Y *ᵥ Sum.elim u v = 0 ∧
      block_symmetric_dilation X *ᵥ Sum.elim u (-v) = 0 ∧
      block_symmetric_dilation Y *ᵥ Sum.elim u (-v) = 0 := by
  dsimp
  let j : Fin (m + n) := ⟨i.1, by
    omega⟩
  let q : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col j
  let u : Fin m → ℝ := fun r ↦ q (finSumFinEquiv (Sum.inl r))
  let v : Fin n → ℝ := fun c ↦ q (finSumFinEquiv (Sum.inr c))
  rcases
      head_dilation_column_block_eigenvector_equations
        (m := m) (n := n) X Y Q hQX hQY i with
    ⟨hheadX, hheadY⟩
  rcases
      head_dilation_column_block_sign_companion_equations
        (m := m) (n := n) X Y Q hQX hQY i with
    ⟨hcompX, hcompY⟩
  have hXi' : (Matrix.toEuclideanLin X).singularValues i = 0 := by
    simpa [singular_value_function_apply] using hXi
  have hYi' : (Matrix.toEuclideanLin Y).singularValues i = 0 := by
    simpa [singular_value_function_apply] using hYi
  constructor
  · -- The inactive head column has eigenvalue `0` for the `X` dilation.
    simpa [hXi'] using hheadX
  · constructor
    · -- The same inactive head column also has eigenvalue `0` for the `Y` dilation.
      simpa [hYi'] using hheadY
    · constructor
      · -- The sign companion inherits the same vanishing eigenvalue for the `X` dilation.
        simpa [hXi'] using hcompX
      · -- The sign companion is likewise killed by the `Y` dilation.
        simpa [hYi'] using hcompY

/-- The active left and right singular directions indexed by the common
head coordinates extend to orthonormal bases on `Fin m` and `Fin n`. -/
private lemma active_head_coordinate_basis_extensions
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix.orthogonalGroup (Fin (m + n)) ℝ)
    (hQX :
      (symmetric_dilation X : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile X) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (hQY :
      (symmetric_dilation Y : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile Y) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ)) :
    ∃ bU : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)),
      ∃ bV : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
        (∀ i : common_active_singular_index_set X Y,
          bU ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_left m n)⟩ =
            (Real.sqrt 2 : ℝ) •
              WithLp.toLp 2
                (fun r ↦
                  ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col
                    ⟨i.1.1, by
                      omega⟩) (finSumFinEquiv (Sum.inl r)))) ∧
        (∀ i : common_active_singular_index_set X Y,
          bV ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_right m n)⟩ =
            (Real.sqrt 2 : ℝ) •
              WithLp.toLp 2
                (fun c ↦
                  ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col
                    ⟨i.1.1, by
                      omega⟩) (finSumFinEquiv (Sum.inr c)))) := by
  classical
  let eU : common_active_singular_index_set X Y ↪ Fin m :=
    ⟨fun i ↦ ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_left m n)⟩,
      by
        intro i j hij
        apply Subtype.ext
        have hij_val : i.1.1 = j.1.1 := by
          simpa using congrArg (fun a : Fin m ↦ a.1) hij
        exact Fin.ext hij_val⟩
  let eV : common_active_singular_index_set X Y ↪ Fin n :=
    ⟨fun i ↦ ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_right m n)⟩,
      by
        intro i j hij
        apply Subtype.ext
        have hij_val : i.1.1 = j.1.1 := by
          simpa using congrArg (fun a : Fin n ↦ a.1) hij
        exact Fin.ext hij_val⟩
  let uFamily : common_active_singular_index_set X Y → EuclideanSpace ℝ (Fin m) :=
    fun i ↦
      (Real.sqrt 2 : ℝ) •
        WithLp.toLp 2
          (fun r ↦
            ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col
              ⟨i.1.1, by
                omega⟩) (finSumFinEquiv (Sum.inl r)))
  let vFamily : common_active_singular_index_set X Y → EuclideanSpace ℝ (Fin n) :=
    fun i ↦
      (Real.sqrt 2 : ℝ) •
        WithLp.toLp 2
          (fun c ↦
            ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col
              ⟨i.1.1, by
                omega⟩) (finSumFinEquiv (Sum.inr c)))
  let invU : Set.range eU → common_active_singular_index_set X Y :=
    fun x ↦ Classical.choose x.2
  let invV : Set.range eV → common_active_singular_index_set X Y :=
    fun x ↦ Classical.choose x.2
  let totalU : Fin m → EuclideanSpace ℝ (Fin m) :=
    fun j ↦
      if h : j ∈ Set.range eU then uFamily (invU ⟨j, h⟩) else 0
  let totalV : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun j ↦
      if h : j ∈ Set.range eV then vFamily (invV ⟨j, h⟩) else 0
  have huFamily : Orthonormal ℝ uFamily := by
    -- The extracted active left family is already orthonormal after the `√2` rescaling.
    simpa [uFamily] using
      scaled_active_left_family_orthonormal (m := m) (n := n) X Y Q hQX hQY
  have hvFamily : Orthonormal ℝ vFamily := by
    -- The same rescaling gives the orthonormal active right family.
    simpa [vFamily] using
      scaled_active_right_family_orthonormal (m := m) (n := n) X Y Q hQX hQY
  have hinvU : Function.Injective invU := by
    intro x y hxy
    apply Subtype.ext
    have hx : eU (invU x) = x.1 := Classical.choose_spec x.2
    have hy : eU (invU y) = y.1 := Classical.choose_spec y.2
    calc
      x.1 = eU (invU x) := by simp [hx]
      _ = eU (invU y) := by rw [hxy]
      _ = y.1 := by simp [hy]
  have hinvV : Function.Injective invV := by
    intro x y hxy
    apply Subtype.ext
    have hx : eV (invV x) = x.1 := Classical.choose_spec x.2
    have hy : eV (invV y) = y.1 := Classical.choose_spec y.2
    calc
      x.1 = eV (invV x) := by simp [hx]
      _ = eV (invV y) := by rw [hxy]
      _ = y.1 := by simp [hy]
  have htotalU :
      Orthonormal ℝ ((Set.range eU).domRestrict totalU) := by
    have hrestrict :
        (Set.range eU).domRestrict totalU = fun x : Set.range eU ↦ uFamily (invU x) := by
      funext x
      rw [Set.domRestrict_apply]
      dsimp [totalU]
      split_ifs with hx
      · have hxsub : (⟨x.1, hx⟩ : Set.range eU) = x := by
          apply Subtype.ext
          rfl
        simp [hxsub, invU]
      · exact (hx x.2).elim
    -- Rewrite the restricted family through the inverse parametrization of the active range.
    rw [hrestrict]
    simpa [Function.comp] using! huFamily.comp invU hinvU
  have htotalV :
      Orthonormal ℝ ((Set.range eV).domRestrict totalV) := by
    have hrestrict :
        (Set.range eV).domRestrict totalV = fun x : Set.range eV ↦ vFamily (invV x) := by
      funext x
      rw [Set.domRestrict_apply]
      dsimp [totalV]
      split_ifs with hx
      · have hxsub : (⟨x.1, hx⟩ : Set.range eV) = x := by
          apply Subtype.ext
          rfl
        simp [hxsub, invV]
      · exact (hx x.2).elim
    -- The right active family is transferred to the embedded head coordinates in the same way.
    rw [hrestrict]
    simpa [Function.comp] using! hvFamily.comp invV hinvV
  have hcardU : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = Fintype.card (Fin m) := by
    simp
  have hcardV : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by
    simp
  rcases
      Orthonormal.exists_orthonormalBasis_extension_of_card_eq
        (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin m)) (ι := Fin m) hcardU htotalU with
    ⟨bU, hbU⟩
  rcases
      Orthonormal.exists_orthonormalBasis_extension_of_card_eq
        (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) (ι := Fin n) hcardV htotalV with
    ⟨bV, hbV⟩
  refine ⟨bU, bV, ?_, ?_⟩
  · intro i
    have hi : eU i ∈ Set.range eU := ⟨i, rfl⟩
    have hpreimage : invU ⟨eU i, hi⟩ = i := by
      apply eU.injective
      exact Classical.choose_spec hi
    -- On active head coordinates, the extended left basis agrees with the extracted family.
    specialize hbU (eU i) hi
    simpa [totalU, hi, hpreimage, uFamily] using! hbU
  · intro i
    have hi : eV i ∈ Set.range eV := ⟨i, rfl⟩
    have hpreimage : invV ⟨eV i, hi⟩ = i := by
      apply eV.injective
      exact Classical.choose_spec hi
    -- The same agreement holds for the extended right basis.
    specialize hbV (eV i) hi
    simpa [totalV, hi, hpreimage, vFamily] using! hbV

/-- Once the active families are extended to head-coordinate bases, the
common singular-vector equations transfer to those basis columns verbatim. -/
private lemma active_basis_extension_column_equations
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix.orthogonalGroup (Fin (m + n)) ℝ)
    (hQX :
      (symmetric_dilation X : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile X) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (hQY :
      (symmetric_dilation Y : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile Y) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (bU : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (bV : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hbU :
      ∀ i : common_active_singular_index_set X Y,
        bU ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_left m n)⟩ =
          (Real.sqrt 2 : ℝ) •
            WithLp.toLp 2
              (fun r ↦
                ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col
                  ⟨i.1.1, by
                    omega⟩) (finSumFinEquiv (Sum.inl r))))
    (hbV :
      ∀ i : common_active_singular_index_set X Y,
        bV ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_right m n)⟩ =
          (Real.sqrt 2 : ℝ) •
            WithLp.toLp 2
              (fun c ↦
                ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col
                  ⟨i.1.1, by
                    omega⟩) (finSumFinEquiv (Sum.inr c)))) :
    ∀ i : common_active_singular_index_set X Y,
      Matrix.toEuclideanLin X
          (bV ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_right m n)⟩) =
        singular_value_function X i.1 •
          bU ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_left m n)⟩ ∧
      Matrix.toEuclideanLin Xᵀ
          (bU ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_left m n)⟩) =
        singular_value_function X i.1 •
          bV ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_right m n)⟩ ∧
      Matrix.toEuclideanLin Y
          (bV ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_right m n)⟩) =
        singular_value_function Y i.1 •
          bU ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_left m n)⟩ ∧
      Matrix.toEuclideanLin Yᵀ
          (bU ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_left m n)⟩) =
        singular_value_function Y i.1 •
          bV ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_right m n)⟩ := by
  intro i
  rcases
      head_dilation_column_common_singular_vector_equations_euclidean
        (m := m) (n := n) X Y Q hQX hQY i.1 with
    ⟨hX, hXt, hY, hYt⟩
  constructor
  · -- Rewrite the active right basis vector back to the extracted head column and scale the
    -- Euclidean singular-vector equation by `√2`.
    calc
      Matrix.toEuclideanLin X
          (bV ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_right m n)⟩)
        = Matrix.toEuclideanLin X
            ((Real.sqrt 2 : ℝ) •
              WithLp.toLp 2
                (fun c ↦
                  ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col
                    ⟨i.1.1, by
                      omega⟩) (finSumFinEquiv (Sum.inr c)))) := by
              rw [hbV i]
      _ = (Real.sqrt 2 : ℝ) •
            Matrix.toEuclideanLin X
              (WithLp.toLp 2
                (fun c ↦
                  ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col
                    ⟨i.1.1, by
                      omega⟩) (finSumFinEquiv (Sum.inr c)))) := by
              rw [map_smul]
      _ = (Real.sqrt 2 : ℝ) •
            (singular_value_function X i.1 •
              WithLp.toLp 2
                (fun r ↦
                  ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col
                    ⟨i.1.1, by
                      omega⟩) (finSumFinEquiv (Sum.inl r)))) := by
              rw [hX]
      _ = singular_value_function X i.1 •
            ((Real.sqrt 2 : ℝ) •
              WithLp.toLp 2
                (fun r ↦
                  ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col
                    ⟨i.1.1, by
                      omega⟩) (finSumFinEquiv (Sum.inl r)))) := by
              simp [smul_smul, mul_comm, mul_left_comm, mul_assoc]
      _ = singular_value_function X i.1 •
            bU ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_left m n)⟩ := by
              rw [hbU i]
  · constructor
    · -- The transpose equation is transferred to the active basis coordinates in the same way.
      calc
        Matrix.toEuclideanLin Xᵀ
            (bU ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_left m n)⟩)
          = Matrix.toEuclideanLin Xᵀ
              ((Real.sqrt 2 : ℝ) •
                WithLp.toLp 2
                  (fun r ↦
                    ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col
                      ⟨i.1.1, by
                        omega⟩) (finSumFinEquiv (Sum.inl r)))) := by
                rw [hbU i]
        _ = (Real.sqrt 2 : ℝ) •
              Matrix.toEuclideanLin Xᵀ
                (WithLp.toLp 2
                  (fun r ↦
                    ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col
                      ⟨i.1.1, by
                        omega⟩) (finSumFinEquiv (Sum.inl r)))) := by
                rw [map_smul]
        _ = (Real.sqrt 2 : ℝ) •
              (singular_value_function X i.1 •
                WithLp.toLp 2
                  (fun c ↦
                    ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col
                      ⟨i.1.1, by
                        omega⟩) (finSumFinEquiv (Sum.inr c)))) := by
                rw [hXt]
        _ = singular_value_function X i.1 •
              ((Real.sqrt 2 : ℝ) •
                WithLp.toLp 2
                  (fun c ↦
                    ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col
                      ⟨i.1.1, by
                        omega⟩) (finSumFinEquiv (Sum.inr c)))) := by
                simp [smul_smul, mul_comm, mul_left_comm, mul_assoc]
        _ = singular_value_function X i.1 •
              bV ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_right m n)⟩ := by
                rw [hbV i]
    · constructor
      · -- The common `Y` equation is transferred with the same basis substitution.
        calc
          Matrix.toEuclideanLin Y
              (bV ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_right m n)⟩)
            = Matrix.toEuclideanLin Y
                ((Real.sqrt 2 : ℝ) •
                  WithLp.toLp 2
                    (fun c ↦
                      ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col
                        ⟨i.1.1, by
                          omega⟩) (finSumFinEquiv (Sum.inr c)))) := by
                  rw [hbV i]
          _ = (Real.sqrt 2 : ℝ) •
                Matrix.toEuclideanLin Y
                  (WithLp.toLp 2
                    (fun c ↦
                      ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col
                        ⟨i.1.1, by
                          omega⟩) (finSumFinEquiv (Sum.inr c)))) := by
                  rw [map_smul]
          _ = (Real.sqrt 2 : ℝ) •
                (singular_value_function Y i.1 •
                  WithLp.toLp 2
                    (fun r ↦
                      ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col
                        ⟨i.1.1, by
                          omega⟩) (finSumFinEquiv (Sum.inl r)))) := by
                  rw [hY]
          _ = singular_value_function Y i.1 •
                ((Real.sqrt 2 : ℝ) •
                  WithLp.toLp 2
                    (fun r ↦
                      ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col
                        ⟨i.1.1, by
                          omega⟩) (finSumFinEquiv (Sum.inl r)))) := by
                  simp [smul_smul, mul_comm, mul_left_comm, mul_assoc]
          _ = singular_value_function Y i.1 •
                bU ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_left m n)⟩ := by
                  rw [hbU i]
      · -- The transpose equation for `Y` closes the active basis-column package.
        calc
          Matrix.toEuclideanLin Yᵀ
              (bU ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_left m n)⟩)
            = Matrix.toEuclideanLin Yᵀ
                ((Real.sqrt 2 : ℝ) •
                  WithLp.toLp 2
                    (fun r ↦
                      ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col
                        ⟨i.1.1, by
                          omega⟩) (finSumFinEquiv (Sum.inl r)))) := by
                  rw [hbU i]
          _ = (Real.sqrt 2 : ℝ) •
                Matrix.toEuclideanLin Yᵀ
                  (WithLp.toLp 2
                    (fun r ↦
                      ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col
                        ⟨i.1.1, by
                          omega⟩) (finSumFinEquiv (Sum.inl r)))) := by
                  rw [map_smul]
          _ = (Real.sqrt 2 : ℝ) •
                (singular_value_function Y i.1 •
                  WithLp.toLp 2
                    (fun c ↦
                      ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col
                        ⟨i.1.1, by
                          omega⟩) (finSumFinEquiv (Sum.inr c)))) := by
                  rw [hYt]
          _ = singular_value_function Y i.1 •
                ((Real.sqrt 2 : ℝ) •
                  WithLp.toLp 2
                    (fun c ↦
                      ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col
                        ⟨i.1.1, by
                          omega⟩) (finSumFinEquiv (Sum.inr c)))) := by
                  simp [smul_smul, mul_comm, mul_left_comm, mul_assoc]
          _ = singular_value_function Y i.1 •
                bV ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_right m n)⟩ := by
                  rw [hbV i]

/-- The active right basis columns carry exactly the squared singular-value
mass of `X` and `Y`. -/
private lemma active_basis_extension_sq_norms
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (bU : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (bV : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (eU : common_active_singular_index_set X Y ↪ Fin m)
    (eV : common_active_singular_index_set X Y ↪ Fin n)
    (hactive_columns :
      ∀ i : common_active_singular_index_set X Y,
        Matrix.toEuclideanLin X (bV (eV i)) =
          singular_value_function X i.1 • bU (eU i) ∧
        Matrix.toEuclideanLin Xᵀ (bU (eU i)) =
          singular_value_function X i.1 • bV (eV i) ∧
        Matrix.toEuclideanLin Y (bV (eV i)) =
          singular_value_function Y i.1 • bU (eU i) ∧
        Matrix.toEuclideanLin Yᵀ (bU (eU i)) =
          singular_value_function Y i.1 • bV (eV i)) :
    ∀ i : common_active_singular_index_set X Y,
      ‖Matrix.toEuclideanLin X (bV (eV i))‖ ^ (2 : ℕ) =
          singular_value_function X i.1 ^ (2 : ℕ) ∧
        ‖Matrix.toEuclideanLin Y (bV (eV i))‖ ^ (2 : ℕ) =
          singular_value_function Y i.1 ^ (2 : ℕ) := by
  intro i
  rcases hactive_columns i with ⟨hX, _, hY, _⟩
  constructor
  · -- Taking norms of the active `X` column equation collapses the basis vector to unit norm.
    rw [hX, norm_smul]
    simp [bU.orthonormal.1 (eU i)]
  · -- The same norm computation on the active `Y` column gives the second square identity.
    rw [hY, norm_smul]
    simp [bU.orthonormal.1 (eU i)]

/-- Exact Frobenius trace exhaustion forces every right basis column
outside the active range to lie in the common kernels of `X` and `Y`. -/
private lemma basis_extension_right_complement_common_kernel_from_trace_exhaustion
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (bV : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (eV : common_active_singular_index_set X Y ↪ Fin n)
    (hactive_sq_norms :
      ∀ i : common_active_singular_index_set X Y,
        ‖Matrix.toEuclideanLin X (bV (eV i))‖ ^ (2 : ℕ) =
            singular_value_function X i.1 ^ (2 : ℕ) ∧
          ‖Matrix.toEuclideanLin Y (bV (eV i))‖ ^ (2 : ℕ) =
            singular_value_function Y i.1 ^ (2 : ℕ))
    (hinactive_eq_zero :
      ∀ i : Fin (min m n), i ∉ common_active_singular_index_set X Y →
        singular_value_function X i = 0 ∧ singular_value_function Y i = 0) :
    ∀ j : Fin n, j ∉ Set.range eV →
      Matrix.toEuclideanLin X (bV j) = 0 ∧ Matrix.toEuclideanLin Y (bV j) = 0 := by
  classical
  let gX : Fin n → ℝ := fun j ↦ ‖Matrix.toEuclideanLin X (bV j)‖ ^ (2 : ℕ)
  let gY : Fin n → ℝ := fun j ↦ ‖Matrix.toEuclideanLin Y (bV j)‖ ^ (2 : ℕ)
  have hactive_sumX :
      (Finset.univ.image eV).sum gX =
        ∑ i : common_active_singular_index_set X Y,
          singular_value_function X i.1 ^ (2 : ℕ) := by
    -- Reindex the active-range sum along the embedding `eV`.
    calc
      (Finset.univ.image eV).sum gX
        = ∑ i : common_active_singular_index_set X Y, gX (eV i) := by
            simpa using
              (Finset.sum_image
                (s := Finset.univ) (g := eV) (f := gX)
                (by
                  intro a ha b hb hab
                  exact eV.injective hab))
      _ = ∑ i : common_active_singular_index_set X Y,
            singular_value_function X i.1 ^ (2 : ℕ) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact (hactive_sq_norms i).1
  have hactive_sumY :
      (Finset.univ.image eV).sum gY =
        ∑ i : common_active_singular_index_set X Y,
          singular_value_function Y i.1 ^ (2 : ℕ) := by
    -- The same reindexing identifies the active `Y` contribution.
    calc
      (Finset.univ.image eV).sum gY
        = ∑ i : common_active_singular_index_set X Y, gY (eV i) := by
            simpa using
              (Finset.sum_image
                (s := Finset.univ) (g := eV) (f := gY)
                (by
                  intro a ha b hb hab
                  exact eV.injective hab))
      _ = ∑ i : common_active_singular_index_set X Y,
            singular_value_function Y i.1 ^ (2 : ℕ) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact (hactive_sq_norms i).2
  have hactive_sigmaX :
      ∑ i : common_active_singular_index_set X Y,
          singular_value_function X i.1 ^ (2 : ℕ) =
        ∑ i : Fin (min m n), singular_value_function X i ^ (2 : ℕ) := by
    let p : Fin (min m n) → Prop := fun i ↦ i ∈ common_active_singular_index_set X Y
    have hactive_filter :
        (Finset.univ.filter p).sum
            (fun i ↦ singular_value_function X i ^ (2 : ℕ)) =
          ∑ i : common_active_singular_index_set X Y,
            singular_value_function X i.1 ^ (2 : ℕ) := by
      simpa using
        (Finset.sum_subtype
          (s := Finset.univ.filter p)
          (h := by
            intro i
            simp [p])
          (f := fun i : Fin (min m n) ↦ singular_value_function X i ^ (2 : ℕ)))
    have hinactive_sum :
        (Finset.univ.filter fun i : Fin (min m n) => ¬ p i).sum
            (fun i ↦ singular_value_function X i ^ (2 : ℕ)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rcases hinactive_eq_zero i (by simpa using hi) with ⟨hXi, _⟩
      have hXi_sq : singular_value_function X i ^ (2 : ℕ) = 0 := by
        rw [hXi]
        simp
      simpa [singular_value_function_apply] using hXi_sq
    have hsplit :
        (Finset.univ.filter p).sum
            (fun i ↦ singular_value_function X i ^ (2 : ℕ)) +
          (Finset.univ.filter fun i : Fin (min m n) => ¬ p i).sum
            (fun i ↦ singular_value_function X i ^ (2 : ℕ)) =
          ∑ i : Fin (min m n), singular_value_function X i ^ (2 : ℕ) := by
      simpa using
        (Finset.sum_filter_add_sum_filter_not
          (s := Finset.univ)
          (p := p)
          (f := fun i ↦ singular_value_function X i ^ (2 : ℕ)))
    linarith
  have hactive_sigmaY :
      ∑ i : common_active_singular_index_set X Y,
          singular_value_function Y i.1 ^ (2 : ℕ) =
        ∑ i : Fin (min m n), singular_value_function Y i ^ (2 : ℕ) := by
    let p : Fin (min m n) → Prop := fun i ↦ i ∈ common_active_singular_index_set X Y
    have hactive_filter :
        (Finset.univ.filter p).sum
            (fun i ↦ singular_value_function Y i ^ (2 : ℕ)) =
          ∑ i : common_active_singular_index_set X Y,
            singular_value_function Y i.1 ^ (2 : ℕ) := by
      simpa using
        (Finset.sum_subtype
          (s := Finset.univ.filter p)
          (h := by
            intro i
            simp [p])
          (f := fun i : Fin (min m n) ↦ singular_value_function Y i ^ (2 : ℕ)))
    have hinactive_sum :
        (Finset.univ.filter fun i : Fin (min m n) => ¬ p i).sum
            (fun i ↦ singular_value_function Y i ^ (2 : ℕ)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rcases hinactive_eq_zero i (by simpa using hi) with ⟨_, hYi⟩
      have hYi_sq : singular_value_function Y i ^ (2 : ℕ) = 0 := by
        rw [hYi]
        simp
      simpa [singular_value_function_apply] using hYi_sq
    have hsplit :
        (Finset.univ.filter p).sum
            (fun i ↦ singular_value_function Y i ^ (2 : ℕ)) +
          (Finset.univ.filter fun i : Fin (min m n) => ¬ p i).sum
            (fun i ↦ singular_value_function Y i ^ (2 : ℕ)) =
          ∑ i : Fin (min m n), singular_value_function Y i ^ (2 : ℕ) := by
      simpa using
        (Finset.sum_filter_add_sum_filter_not
          (s := Finset.univ)
          (p := p)
          (f := fun i ↦ singular_value_function Y i ^ (2 : ℕ)))
    linarith
  have htotalX :
      (Finset.univ.image eV).sum gX = ∑ j : Fin n, gX j := by
    -- The active contribution already exhausts the full Frobenius trace of `X`.
    calc
      (Finset.univ.image eV).sum gX
        = ∑ i : common_active_singular_index_set X Y,
            singular_value_function X i.1 ^ (2 : ℕ) := hactive_sumX
      _ = ∑ i : Fin (min m n), singular_value_function X i ^ (2 : ℕ) := hactive_sigmaX
      _ = Matrix.trace (Xᵀ * X) := sum_sq_singular_values_eq_trace_transpose_mul X
      _ = ∑ j : Fin n, gX j := by
            simpa [gX] using
              (sum_sq_norm_toEuclideanLin_on_orthonormalBasis_eq_trace_transpose_mul X bV).symm
  have htotalY :
      (Finset.univ.image eV).sum gY = ∑ j : Fin n, gY j := by
    -- The same exact exhaustion argument works for `Y`.
    calc
      (Finset.univ.image eV).sum gY
        = ∑ i : common_active_singular_index_set X Y,
            singular_value_function Y i.1 ^ (2 : ℕ) := hactive_sumY
      _ = ∑ i : Fin (min m n), singular_value_function Y i ^ (2 : ℕ) := hactive_sigmaY
      _ = Matrix.trace (Yᵀ * Y) := sum_sq_singular_values_eq_trace_transpose_mul Y
      _ = ∑ j : Fin n, gY j := by
            simpa [gY] using
              (sum_sq_norm_toEuclideanLin_on_orthonormalBasis_eq_trace_transpose_mul Y bV).symm
  have hcomp_sumX : (Finset.univ.image eV)ᶜ.sum gX = 0 := by
    -- The complement sum must vanish because the active part already equals the total trace.
    have hsplit := Finset.sum_add_sum_compl (Finset.univ.image eV) gX
    linarith
  have hcomp_sumY : (Finset.univ.image eV)ᶜ.sum gY = 0 := by
    -- The same complement sum vanishes for `Y`.
    have hsplit := Finset.sum_add_sum_compl (Finset.univ.image eV) gY
    linarith
  have hcomp_zeroX :
      ∀ j ∈ (Finset.univ.image eV)ᶜ, gX j = 0 := by
    exact
      (Finset.sum_eq_zero_iff_of_nonneg
        (by
          intro j hj
          positivity)).1 hcomp_sumX
  have hcomp_zeroY :
      ∀ j ∈ (Finset.univ.image eV)ᶜ, gY j = 0 := by
    exact
      (Finset.sum_eq_zero_iff_of_nonneg
        (by
          intro j hj
          positivity)).1 hcomp_sumY
  intro j hj
  have hjmem : j ∈ (Finset.univ.image eV)ᶜ := by
    simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and]
    exact hj
  constructor
  · -- A zero square norm on the complement forces the corresponding `X` column to vanish.
    have hsq : gX j = 0 := hcomp_zeroX j hjmem
    have hnorm : ‖Matrix.toEuclideanLin X (bV j)‖ = 0 := eq_zero_of_pow_eq_zero hsq
    exact norm_eq_zero.mp hnorm
  · -- The identical argument yields the `Y`-kernel statement.
    have hsq : gY j = 0 := hcomp_zeroY j hjmem
    have hnorm : ‖Matrix.toEuclideanLin Y (bV j)‖ = 0 := eq_zero_of_pow_eq_zero hsq
    exact norm_eq_zero.mp hnorm

/-- If a right basis column is outside the active range, then every entry
in the corresponding column of both rectangular singular-value diagonal matrices vanishes. -/
private lemma singular_value_diagonal_entry_eq_zero_of_not_mem_active_range
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (eV : common_active_singular_index_set X Y ↪ Fin n)
    (heV : ∀ i : common_active_singular_index_set X Y, (eV i).1 = i.1.1) :
    ∀ {j : Fin n}, j ∉ Set.range eV →
      ∀ i : Fin m,
        singular_value_diagonal_matrix X i j = 0 ∧
          singular_value_diagonal_matrix Y i j = 0 := by
  intro j hj i
  constructor
  · -- On a complement column, the diagonal branch would create an active index, contradicting
    -- `j ∉ Set.range eV`; hence every `X` entry in that column is zero.
    rw [singular_value_diagonal_matrix_apply]
    by_cases hij : i.1 = j.1
    · have hjlt : j.1 < min m n := Nat.lt_min.mpr ⟨hij.symm ▸ i.2, j.2⟩
      have hnot_active :
          ¬ (singular_value_function X ⟨j.1, hjlt⟩ ≠ 0 ∨
              singular_value_function Y ⟨j.1, hjlt⟩ ≠ 0) := by
        intro hactive
        let k : common_active_singular_index_set X Y := ⟨⟨j.1, hjlt⟩, hactive⟩
        apply hj
        refine ⟨k, ?_⟩
        apply Fin.ext
        simpa [k, heV k]
      have hXzero : singular_value_function X ⟨j.1, hjlt⟩ = 0 := by
        by_contra hX
        exact hnot_active (Or.inl hX)
      rw [dite_eq_left hij]
      have hindex :
          (⟨i.1, Nat.lt_min.mpr ⟨i.2, hij ▸ j.2⟩⟩ : Fin (min m n)) = ⟨j.1, hjlt⟩ := by
        apply Fin.ext
        exact hij
      rw [hindex, hXzero]
    · simp [hij]
  · -- The same active-range contradiction makes the `Y` column vanish entrywise as well.
    rw [singular_value_diagonal_matrix_apply]
    by_cases hij : i.1 = j.1
    · have hjlt : j.1 < min m n := Nat.lt_min.mpr ⟨hij.symm ▸ i.2, j.2⟩
      have hnot_active :
          ¬ (singular_value_function X ⟨j.1, hjlt⟩ ≠ 0 ∨
              singular_value_function Y ⟨j.1, hjlt⟩ ≠ 0) := by
        intro hactive
        let k : common_active_singular_index_set X Y := ⟨⟨j.1, hjlt⟩, hactive⟩
        apply hj
        refine ⟨k, ?_⟩
        apply Fin.ext
        simpa [k, heV k]
      have hYzero : singular_value_function Y ⟨j.1, hjlt⟩ = 0 := by
        by_contra hY
        exact hnot_active (Or.inr hY)
      rw [dite_eq_left hij]
      have hindex :
          (⟨i.1, Nat.lt_min.mpr ⟨i.2, hij ▸ j.2⟩⟩ : Fin (min m n)) = ⟨j.1, hjlt⟩ := by
        apply Fin.ext
        exact hij
      rw [hindex, hYzero]
    · simp [hij]

/-- Once the active columns are matched and the right-basis complement is
in the common kernels, the basis extensions assemble into the rectangular diagonalizations
`X * V = U * Σ_X` and `Y * V = U * Σ_Y`. -/
private lemma paired_column_basis_extension_columnwise_diagonalization
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (bU : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    (bV : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (eU : common_active_singular_index_set X Y ↪ Fin m)
    (eV : common_active_singular_index_set X Y ↪ Fin n)
    (heU : ∀ i : common_active_singular_index_set X Y, (eU i).1 = i.1.1)
    (heV : ∀ i : common_active_singular_index_set X Y, (eV i).1 = i.1.1)
    (hactive_columns :
      ∀ i : common_active_singular_index_set X Y,
        Matrix.toEuclideanLin X (bV (eV i)) =
          singular_value_function X i.1 • bU (eU i) ∧
        Matrix.toEuclideanLin Xᵀ (bU (eU i)) =
          singular_value_function X i.1 • bV (eV i) ∧
        Matrix.toEuclideanLin Y (bV (eV i)) =
          singular_value_function Y i.1 • bU (eU i) ∧
        Matrix.toEuclideanLin Yᵀ (bU (eU i)) =
          singular_value_function Y i.1 • bV (eV i))
    (hkernel :
      ∀ j : Fin n, j ∉ Set.range eV →
        Matrix.toEuclideanLin X (bV j) = 0 ∧ Matrix.toEuclideanLin Y (bV j) = 0)
    (hzero_diagonal :
      ∀ {j : Fin n}, j ∉ Set.range eV →
        ∀ i : Fin m,
          singular_value_diagonal_matrix X i j = 0 ∧
            singular_value_diagonal_matrix Y i j = 0) :
    ∃ U : Matrix.orthogonalGroup (Fin m) ℝ,
      ∃ V : Matrix.orthogonalGroup (Fin n) ℝ,
        X * (V : Matrix (Fin n) (Fin n) ℝ) =
            (U : Matrix (Fin m) (Fin m) ℝ) * singular_value_diagonal_matrix X ∧
          Y * (V : Matrix (Fin n) (Fin n) ℝ) =
            (U : Matrix (Fin m) (Fin m) ℝ) * singular_value_diagonal_matrix Y := by
  have hUorth :
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.toMatrix bU.toBasis ∈
        Matrix.orthogonalGroup (Fin m) ℝ := by
    -- The matrix whose columns are the `bU` basis vectors is orthogonal.
    simpa using
      (EuclideanSpace.basisFun (Fin m) ℝ).toMatrix_orthonormalBasis_mem_orthogonal bU
  have hVorth :
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix bV.toBasis ∈
        Matrix.orthogonalGroup (Fin n) ℝ := by
    -- The same construction turns `bV` into an orthogonal matrix.
    simpa using
      (EuclideanSpace.basisFun (Fin n) ℝ).toMatrix_orthonormalBasis_mem_orthogonal bV
  let U : Matrix.orthogonalGroup (Fin m) ℝ :=
    ⟨(EuclideanSpace.basisFun (Fin m) ℝ).toBasis.toMatrix bU.toBasis, hUorth⟩
  let V : Matrix.orthogonalGroup (Fin n) ℝ :=
    ⟨(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix bV.toBasis, hVorth⟩
  refine ⟨U, V, ?_, ?_⟩
  · ext i j
    by_cases hj : j ∈ Set.range eV
    · rcases hj with ⟨k, rfl⟩
      rcases hactive_columns k with ⟨hX, _, _, _⟩
      have hcoord :
          (Matrix.toEuclideanLin X (bV (eV k))).ofLp i =
            (singular_value_function X k.1 • bU (eU k)).ofLp i := by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp i) hX
      have hleft :
          (X * (V : Matrix (Fin n) (Fin n) ℝ)) i (eV k) =
            (Matrix.toEuclideanLin X (bV (eV k))) i := by
        simp [V, Matrix.toLpLin_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
          Module.Basis.toMatrix_apply]
      have hright :
          ((U : Matrix (Fin m) (Fin m) ℝ) * singular_value_diagonal_matrix X) i (eV k) =
            (singular_value_function X k.1 • bU (eU k)).ofLp i := by
        have hek : (eU k).1 = (eV k).1 := (heU k).trans (heV k).symm
        rw [Matrix.mul_apply]
        rw [Fintype.sum_eq_single (eU k)]
        · have hkdiag :
              singular_value_diagonal_matrix X (eU k) (eV k) =
                singular_value_function X k.1 := by
            rw [singular_value_diagonal_matrix_apply]
            rw [dite_eq_left hek]
            have hkindex :
                (⟨(eU k).1, Nat.lt_min.mpr ⟨(eU k).2, hek ▸ (eV k).2⟩⟩ :
                  Fin (min m n)) = k.1 := by
              apply Fin.ext
              simp [heU k]
            rw [hkindex]
          rw [hkdiag]
          simp [U, Module.Basis.toMatrix_apply, smul_eq_mul, mul_comm]
        · intro l hl
          have hne : l.1 ≠ (eV k).1 := by
            intro hlval
            apply hl
            apply Fin.ext
            exact hlval.trans ((heU k).trans (heV k).symm).symm
          simp [singular_value_diagonal_matrix, hne]
      calc
        (X * (V : Matrix (Fin n) (Fin n) ℝ)) i (eV k)
          = (Matrix.toEuclideanLin X (bV (eV k))) i := hleft
        _ = (singular_value_function X k.1 • bU (eU k)).ofLp i := hcoord
        _ = ((U : Matrix (Fin m) (Fin m) ℝ) * singular_value_diagonal_matrix X) i (eV k) :=
              hright.symm
    · have hleft :
          (X * (V : Matrix (Fin n) (Fin n) ℝ)) i j =
            (Matrix.toEuclideanLin X (bV j)) i := by
        simp [V, Matrix.toLpLin_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
          Module.Basis.toMatrix_apply]
      have hright :
          ((U : Matrix (Fin m) (Fin m) ℝ) * singular_value_diagonal_matrix X) i j = 0 := by
        rw [Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro l hl
        simp [(hzero_diagonal hj l).1]
      rcases hkernel j hj with ⟨hXj, _⟩
      calc
        (X * (V : Matrix (Fin n) (Fin n) ℝ)) i j
          = (Matrix.toEuclideanLin X (bV j)) i := hleft
        _ = 0 := by simp [hXj]
        _ = ((U : Matrix (Fin m) (Fin m) ℝ) * singular_value_diagonal_matrix X) i j :=
              hright.symm
  · ext i j
    by_cases hj : j ∈ Set.range eV
    · rcases hj with ⟨k, rfl⟩
      rcases hactive_columns k with ⟨_, _, hY, _⟩
      have hcoord :
          (Matrix.toEuclideanLin Y (bV (eV k))).ofLp i =
            (singular_value_function Y k.1 • bU (eU k)).ofLp i := by
        simpa using congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v.ofLp i) hY
      have hleft :
          (Y * (V : Matrix (Fin n) (Fin n) ℝ)) i (eV k) =
            (Matrix.toEuclideanLin Y (bV (eV k))) i := by
        simp [V, Matrix.toLpLin_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
          Module.Basis.toMatrix_apply]
      have hright :
          ((U : Matrix (Fin m) (Fin m) ℝ) * singular_value_diagonal_matrix Y) i (eV k) =
            (singular_value_function Y k.1 • bU (eU k)).ofLp i := by
        have hek : (eU k).1 = (eV k).1 := (heU k).trans (heV k).symm
        rw [Matrix.mul_apply]
        rw [Fintype.sum_eq_single (eU k)]
        · have hkdiag :
              singular_value_diagonal_matrix Y (eU k) (eV k) =
                singular_value_function Y k.1 := by
            rw [singular_value_diagonal_matrix_apply]
            rw [dite_eq_left hek]
            have hkindex :
                (⟨(eU k).1, Nat.lt_min.mpr ⟨(eU k).2, hek ▸ (eV k).2⟩⟩ :
                  Fin (min m n)) = k.1 := by
              apply Fin.ext
              simp [heU k]
            rw [hkindex]
          rw [hkdiag]
          simp [U, Module.Basis.toMatrix_apply, smul_eq_mul, mul_comm]
        · intro l hl
          have hne : l.1 ≠ (eV k).1 := by
            intro hlval
            apply hl
            apply Fin.ext
            exact hlval.trans ((heU k).trans (heV k).symm).symm
          simp [singular_value_diagonal_matrix, hne]
      calc
        (Y * (V : Matrix (Fin n) (Fin n) ℝ)) i (eV k)
          = (Matrix.toEuclideanLin Y (bV (eV k))) i := hleft
        _ = (singular_value_function Y k.1 • bU (eU k)).ofLp i := hcoord
        _ = ((U : Matrix (Fin m) (Fin m) ℝ) * singular_value_diagonal_matrix Y) i (eV k) :=
              hright.symm
    · have hleft :
          (Y * (V : Matrix (Fin n) (Fin n) ℝ)) i j =
            (Matrix.toEuclideanLin Y (bV j)) i := by
        simp [V, Matrix.toLpLin_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
          Module.Basis.toMatrix_apply]
      have hright :
          ((U : Matrix (Fin m) (Fin m) ℝ) * singular_value_diagonal_matrix Y) i j = 0 := by
        rw [Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro l hl
        simp [(hzero_diagonal hj l).2]
      rcases hkernel j hj with ⟨_, hYj⟩
      calc
        (Y * (V : Matrix (Fin n) (Fin n) ℝ)) i j
          = (Matrix.toEuclideanLin Y (bV j)) i := hleft
        _ = 0 := by simp [hYj]
        _ = ((U : Matrix (Fin m) (Fin m) ℝ) * singular_value_diagonal_matrix Y) i j :=
              hright.symm

/-- A common ordered dilation diagonalization yields a
simultaneous nonincreasing singular value decomposition of the original rectangular matrices. -/
private lemma paired_column_extraction_from_common_ordered_dilation_basis
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix.orthogonalGroup (Fin (m + n)) ℝ)
    (hQX :
      (symmetric_dilation X : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile X) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (hQY :
      (symmetric_dilation Y : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile Y) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ)) :
    has_simultaneous_nonincreasing_singular_value_decomposition X Y := by
  -- Extract the active singular directions and extend them to orthonormal bases.
  let S : Set (Fin (min m n)) :=
    common_active_singular_index_set X Y
  have hhead_columns :
      ∀ i : Fin (min m n),
        let j : Fin (m + n) := ⟨i.1, by
          omega⟩
        let q : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col j
        let u : Fin m → ℝ := fun r ↦ q (finSumFinEquiv (Sum.inl r))
        let v : Fin n → ℝ := fun c ↦ q (finSumFinEquiv (Sum.inr c))
        X.mulVec v = singular_value_function X i • u ∧
          Xᵀ.mulVec u = singular_value_function X i • v ∧
          Y.mulVec v = singular_value_function Y i • u ∧
          Yᵀ.mulVec u = singular_value_function Y i • v := by
    intro i
    exact head_dilation_column_common_singular_vector_equations
      (m := m) (n := n) X Y Q hQX hQY i
  have hcompanion_columns :
      ∀ i : Fin (min m n),
        let j : Fin (m + n) := ⟨i.1, by
          omega⟩
        let q : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col j
        let u : Fin m → ℝ := fun r ↦ q (finSumFinEquiv (Sum.inl r))
        let v : Fin n → ℝ := fun c ↦ q (finSumFinEquiv (Sum.inr c))
        block_symmetric_dilation X *ᵥ Sum.elim u (-v) =
            -singular_value_function X i • Sum.elim u (-v) ∧
          block_symmetric_dilation Y *ᵥ Sum.elim u (-v) =
            -singular_value_function Y i • Sum.elim u (-v) := by
    intro i
    exact head_dilation_column_block_sign_companion_equations
      (m := m) (n := n) X Y Q hQX hQY i
  have hinactive_eq_zero :
      ∀ i : Fin (min m n), i ∉ S →
        singular_value_function X i = 0 ∧ singular_value_function Y i = 0 := by
    intro i hi
    have hi' :
        ¬ (singular_value_function X i ≠ 0 ∨ singular_value_function Y i ≠ 0) := by
      simpa [S, common_active_singular_index_set] using hi
    constructor
    · by_contra hXi
      exact hi' (Or.inl hXi)
    · by_contra hYi
      exact hi' (Or.inr hYi)
  have hactive_block_products :
      ∀ i j : Fin (min m n), i ∈ S → j ∈ S →
        let ji : Fin (m + n) := ⟨i.1, by
          omega⟩
        let jj : Fin (m + n) := ⟨j.1, by
          omega⟩
        let qi : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col ji
        let qj : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col jj
        let ui : Fin m → ℝ := fun r ↦ qi (finSumFinEquiv (Sum.inl r))
        let vi : Fin n → ℝ := fun c ↦ qi (finSumFinEquiv (Sum.inr c))
        let uj : Fin m → ℝ := fun r ↦ qj (finSumFinEquiv (Sum.inl r))
        let vj : Fin n → ℝ := fun c ↦ qj (finSumFinEquiv (Sum.inr c))
        dotProduct ui uj = (if i = j then (1 : ℝ) / 2 else (0 : ℝ)) ∧
          dotProduct vi vj = (if i = j then (1 : ℝ) / 2 else (0 : ℝ)) := by
    intro i j hiS hjS
    exact active_head_dilation_column_block_dotProduct_eq_half_ite
      (m := m) (n := n) X Y Q hQX hQY i j hiS hjS
  have hhead_columns_euclidean :
      ∀ i : Fin (min m n),
        let j : Fin (m + n) := ⟨i.1, by
          omega⟩
        let q : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col j
        let u : Fin m → ℝ := fun r ↦ q (finSumFinEquiv (Sum.inl r))
        let v : Fin n → ℝ := fun c ↦ q (finSumFinEquiv (Sum.inr c))
        Matrix.toEuclideanLin X (WithLp.toLp 2 v) =
            singular_value_function X i • WithLp.toLp 2 u ∧
          Matrix.toEuclideanLin Xᵀ (WithLp.toLp 2 u) =
            singular_value_function X i • WithLp.toLp 2 v ∧
          Matrix.toEuclideanLin Y (WithLp.toLp 2 v) =
            singular_value_function Y i • WithLp.toLp 2 u ∧
          Matrix.toEuclideanLin Yᵀ (WithLp.toLp 2 u) =
            singular_value_function Y i • WithLp.toLp 2 v := by
    intro i
    exact head_dilation_column_common_singular_vector_equations_euclidean
      (m := m) (n := n) X Y Q hQX hQY i
  have hscaled_active_left_orthonormal :
      Orthonormal ℝ
        (fun i : ↥S ↦
          (Real.sqrt 2 : ℝ) •
            WithLp.toLp 2
              (fun r ↦
                ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col
                  ⟨i.1.1, by
                    omega⟩) (finSumFinEquiv (Sum.inl r)))) := by
    -- Package the left active family into a reusable orthonormality statement for basis extension.
    simpa [S] using
      scaled_active_left_family_orthonormal (m := m) (n := n) X Y Q hQX hQY
  have hscaled_active_right_orthonormal :
      Orthonormal ℝ
        (fun i : ↥S ↦
          (Real.sqrt 2 : ℝ) •
            WithLp.toLp 2
              (fun c ↦
                ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col
                  ⟨i.1.1, by
                    omega⟩) (finSumFinEquiv (Sum.inr c)))) := by
    -- The right active family has the same orthonormality package.
    simpa [S] using
      scaled_active_right_family_orthonormal (m := m) (n := n) X Y Q hQX hQY
  have hinactive_zero :
      ∀ i : Fin (min m n), i ∉ S →
        let j : Fin (m + n) := ⟨i.1, by
          omega⟩
        let q : Fin (m + n) → ℝ := (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ).col j
        let u : Fin m → ℝ := fun r ↦ q (finSumFinEquiv (Sum.inl r))
        let v : Fin n → ℝ := fun c ↦ q (finSumFinEquiv (Sum.inr c))
        block_symmetric_dilation X *ᵥ Sum.elim u v = 0 ∧
          block_symmetric_dilation Y *ᵥ Sum.elim u v = 0 ∧
        block_symmetric_dilation X *ᵥ Sum.elim u (-v) = 0 ∧
          block_symmetric_dilation Y *ᵥ Sum.elim u (-v) = 0 := by
    intro i hi
    rcases hinactive_eq_zero i hi with ⟨hXi, hYi⟩
    exact inactive_head_columns_are_joint_zero_eigenvectors
      (m := m) (n := n) X Y Q hQX hQY i hXi hYi
  rcases
      active_head_coordinate_basis_extensions
        (m := m) (n := n) X Y Q hQX hQY with
    ⟨bU, bV, hbU, hbV⟩
  have hactive_columns :
      ∀ i : common_active_singular_index_set X Y,
        Matrix.toEuclideanLin X
            (bV ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_right m n)⟩) =
          singular_value_function X i.1 •
            bU ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_left m n)⟩ ∧
        Matrix.toEuclideanLin Xᵀ
            (bU ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_left m n)⟩) =
          singular_value_function X i.1 •
            bV ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_right m n)⟩ ∧
        Matrix.toEuclideanLin Y
            (bV ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_right m n)⟩) =
          singular_value_function Y i.1 •
            bU ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_left m n)⟩ ∧
        Matrix.toEuclideanLin Yᵀ
            (bU ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_left m n)⟩) =
          singular_value_function Y i.1 •
            bV ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_right m n)⟩ := by
    -- The extended bases satisfy the singular-vector equations on the active head indices.
    intro i
    exact
      active_basis_extension_column_equations
        (m := m) (n := n) X Y Q hQX hQY bU bV hbU hbV i
  let eU : common_active_singular_index_set X Y ↪ Fin m :=
    ⟨fun i ↦ ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_left m n)⟩,
      by
        intro i j hij
        apply Subtype.ext
        have hij_val : i.1.1 = j.1.1 := by
          simpa using congrArg (fun a : Fin m ↦ a.1) hij
        exact Fin.ext hij_val⟩
  let eV : common_active_singular_index_set X Y ↪ Fin n :=
    ⟨fun i ↦ ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_right m n)⟩,
      by
        intro i j hij
        apply Subtype.ext
        have hij_val : i.1.1 = j.1.1 := by
          simpa using congrArg (fun a : Fin n ↦ a.1) hij
        exact Fin.ext hij_val⟩
  have heU : ∀ i : common_active_singular_index_set X Y, (eU i).1 = i.1.1 := by
    intro i
    rfl
  have heV : ∀ i : common_active_singular_index_set X Y, (eV i).1 = i.1.1 := by
    intro i
    rfl
  have hactive_columns' :
      ∀ i : common_active_singular_index_set X Y,
        Matrix.toEuclideanLin X (bV (eV i)) =
          singular_value_function X i.1 • bU (eU i) ∧
        Matrix.toEuclideanLin Xᵀ (bU (eU i)) =
          singular_value_function X i.1 • bV (eV i) ∧
        Matrix.toEuclideanLin Y (bV (eV i)) =
          singular_value_function Y i.1 • bU (eU i) ∧
        Matrix.toEuclideanLin Yᵀ (bU (eU i)) =
          singular_value_function Y i.1 • bV (eV i) := by
    -- Repackage the active equations in terms of the explicit head embeddings `eU` and `eV`.
    intro i
    have hu : eU i = ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_left m n)⟩ :=
      Fin.ext (heU i)
    have hv : eV i = ⟨i.1.1, Nat.lt_of_lt_of_le i.1.2 (Nat.min_le_right m n)⟩ :=
      Fin.ext (heV i)
    simpa only [hu, hv] using hactive_columns i
  have hactive_sq_norms :
      ∀ i : common_active_singular_index_set X Y,
        ‖Matrix.toEuclideanLin X (bV (eV i))‖ ^ (2 : ℕ) =
            singular_value_function X i.1 ^ (2 : ℕ) ∧
          ‖Matrix.toEuclideanLin Y (bV (eV i))‖ ^ (2 : ℕ) =
            singular_value_function Y i.1 ^ (2 : ℕ) := by
    -- The active column equations already identify the full Frobenius mass of the active range.
    exact active_basis_extension_sq_norms X Y bU bV eU eV hactive_columns'
  have hkernel :
      ∀ j : Fin n, j ∉ Set.range eV →
        Matrix.toEuclideanLin X (bV j) = 0 ∧ Matrix.toEuclideanLin Y (bV j) = 0 := by
    -- Exact trace exhaustion on the right basis leaves no mass on the complement columns.
    exact
      basis_extension_right_complement_common_kernel_from_trace_exhaustion
        X Y bV eV hactive_sq_norms (by
          intro i hi
          simpa [S] using hinactive_eq_zero i hi)
  have hzero_diagonal :
      ∀ {j : Fin n}, j ∉ Set.range eV →
        ∀ i : Fin m,
          singular_value_diagonal_matrix X i j = 0 ∧
            singular_value_diagonal_matrix Y i j = 0 := by
    -- Outside the active range, the rectangular diagonal matrices have zero columns.
    exact singular_value_diagonal_entry_eq_zero_of_not_mem_active_range X Y eV heV
  rcases
      paired_column_basis_extension_columnwise_diagonalization
        X Y bU bV eU eV heU heV hactive_columns' hkernel hzero_diagonal with
    ⟨U, V, hXV, hYV⟩
  have hVleft :
      (V : Matrix (Fin n) (Fin n) ℝ) * ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff
      (A := (V : Matrix (Fin n) (Fin n) ℝ)) (R := ℝ)).1 V.2
  refine ⟨U, V, ?_, ?_⟩
  · -- Right-multiply the columnwise diagonalization by `Vᵀ` to recover the SVD formula for `X`.
    calc
      X = X * (1 : Matrix (Fin n) (Fin n) ℝ) := by simp
      _ = X * ((V : Matrix (Fin n) (Fin n) ℝ) * ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ)) := by
            rw [hVleft]
      _ = (X * (V : Matrix (Fin n) (Fin n) ℝ)) * ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
            simp [Matrix.mul_assoc]
      _ =
          ((U : Matrix (Fin m) (Fin m) ℝ) * singular_value_diagonal_matrix X) *
            ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
              rw [hXV]
      _ =
          (U : Matrix (Fin m) (Fin m) ℝ) * singular_value_diagonal_matrix X *
            ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
              simp [Matrix.mul_assoc]
  · -- The identical right-multiplication argument gives the SVD formula for `Y`.
    calc
      Y = Y * (1 : Matrix (Fin n) (Fin n) ℝ) := by simp
      _ = Y * ((V : Matrix (Fin n) (Fin n) ℝ) * ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ)) := by
            rw [hVleft]
      _ = (Y * (V : Matrix (Fin n) (Fin n) ℝ)) * ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
            simp [Matrix.mul_assoc]
      _ =
          ((U : Matrix (Fin m) (Fin m) ℝ) * singular_value_diagonal_matrix Y) *
            ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
              rw [hYV]
      _ =
          (U : Matrix (Fin m) (Fin m) ℝ) * singular_value_diagonal_matrix Y *
            ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
              simp [Matrix.mul_assoc]

/-- A common ordered dilation diagonalization yields a
simultaneous nonincreasing singular value decomposition of the original rectangular matrices. -/
lemma common_ordered_dilation_diagonalization_implies_simultaneous_svd
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix.orthogonalGroup (Fin (m + n)) ℝ)
    (hQX :
      (symmetric_dilation X : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile X) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ))
    (hQY :
      (symmetric_dilation Y : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) =
        (Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
          Matrix.diagonal (signed_singular_value_profile Y) *
          ((Q : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)ᵀ)) :
    has_simultaneous_nonincreasing_singular_value_decomposition X Y := by
  have hcomm :
      symmetric_dilation X * symmetric_dilation Y =
        symmetric_dilation Y * symmetric_dilation X := by
    -- First isolate the commuting consequence of the common ordered diagonal basis.
    exact common_ordered_dilation_diagonalization_commute X Y Q hQX hQY
  have hcross :
      (Xᵀ * Y).IsSymm ∧ (X * Yᵀ).IsSymm := by
    -- The common dilation basis makes both rectangular cross-Gram matrices symmetric.
    exact symmetric_dilation_commute_implies_cross_gram_isSymm X Y hcomm
  exact paired_column_extraction_from_common_ordered_dilation_basis
    (m := m) (n := n) X Y Q hQX hQY

/-- Equality in Fan's inequality for the two symmetric dilations
yields a simultaneous nonincreasing singular value decomposition of the original
rectangular matrices. -/
private lemma simultaneous_svd_of_dilation_fan_equality
    (X Y : Matrix (Fin m) (Fin n) ℝ)
    (hEq :
      Matrix.trace
          (((symmetric_dilation_symmetricMatrix X : symmetricMatrices (m + n)) :
              Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
            ((symmetric_dilation_symmetricMatrix Y : symmetricMatrices (m + n)) :
              Matrix (Fin (m + n)) (Fin (m + n)) ℝ)) =
        dotProduct
          (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix X))
          (symmetric_eigenvalue_function (symmetric_dilation_symmetricMatrix Y))) :
    has_simultaneous_nonincreasing_singular_value_decomposition X Y := by
  rcases dilation_fan_equality_implies_common_ordered_diagonalization X Y hEq with
    ⟨Q, hQX, hQY⟩
  exact common_ordered_dilation_diagonalization_implies_simultaneous_svd X Y Q hQX hQY

/-- Von Neumann's trace inequality for real `m × n` matrices says that the
Frobenius pairing `Tr(Xᵀ Y)` is bounded above by the Euclidean pairing of the ordered singular
value vectors `σ(X)` and `σ(Y)`. -/
theorem von_neumann_trace_inequality (X Y : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.trace (Xᵀ * Y) ≤
      dotProduct (singular_value_function X) (singular_value_function Y) := by
  let dX : symmetricMatrices (m + n) := symmetric_dilation_symmetricMatrix X
  let dY : symmetricMatrices (m + n) := symmetric_dilation_symmetricMatrix Y
  have hFan :
      Matrix.trace ((dX : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
        (dY : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)) ≤
        dotProduct (symmetric_eigenvalue_function dX) (symmetric_eigenvalue_function dY) :=
    fan_inequality_trace_le_dotProduct_symmetric_eigenvalue_function dX dY
  have hScaled :
      2 * Matrix.trace (Xᵀ * Y) ≤
        2 * dotProduct (singular_value_function X) (singular_value_function Y) := by
    -- Apply the symmetric trace bound to the two dilations.
    calc
      2 * Matrix.trace (Xᵀ * Y)
        = Matrix.trace ((dX : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
            (dY : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)) := by
              simpa [dX, dY] using!
                (symmetric_dilation_trace_mul_eq_two_trace_transpose_mul X Y).symm
      _ ≤ dotProduct (symmetric_eigenvalue_function dX) (symmetric_eigenvalue_function dY) := hFan
      _ = 2 * dotProduct (singular_value_function X) (singular_value_function Y) := by
            simpa [dX, dY] using
              dotProduct_symmetric_eigenvalue_function_symmetric_dilation X Y
  linarith

/-- Equality in von Neumann's trace inequality holds exactly when `X` and `Y`
admit a simultaneous nonincreasing singular value decomposition. -/
theorem von_neumann_trace_inequality_eq_iff
    (X Y : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.trace (Xᵀ * Y) =
        dotProduct (singular_value_function X) (singular_value_function Y) ↔
      has_simultaneous_nonincreasing_singular_value_decomposition X Y := by
  constructor
  · intro hEq
    let dX : symmetricMatrices (m + n) := symmetric_dilation_symmetricMatrix X
    let dY : symmetricMatrices (m + n) := symmetric_dilation_symmetricMatrix Y
    have hDilEq :
        Matrix.trace ((dX : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
            (dY : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)) =
          dotProduct (symmetric_eigenvalue_function dX) (symmetric_eigenvalue_function dY) := by
      -- Transfer equality to the trace pairing of the dilations.
      calc
        Matrix.trace ((dX : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) *
            (dY : Matrix (Fin (m + n)) (Fin (m + n)) ℝ))
          = 2 * Matrix.trace (Xᵀ * Y) := by
              simpa [dX, dY] using!
                symmetric_dilation_trace_mul_eq_two_trace_transpose_mul X Y
        _ = 2 * dotProduct (singular_value_function X) (singular_value_function Y) := by
              rw [hEq]
        _ = dotProduct (symmetric_eigenvalue_function dX) (symmetric_eigenvalue_function dY) := by
              symm
              simpa [dX, dY] using
                dotProduct_symmetric_eigenvalue_function_symmetric_dilation X Y
    exact simultaneous_svd_of_dilation_fan_equality
      X Y hDilEq
  · intro hXY
    -- Substituting the common orthogonal singular-value factors collapses the trace to the
    -- diagonal singular-value dot product.
    exact trace_eq_dotProduct_of_simultaneous_svd X Y hXY
