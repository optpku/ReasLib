/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Analysis.Matrix.Diag
public import ReasLib.Analysis.Matrix.SingularValues
public import ReasLib.Analysis.Matrix.VonNeumann
public import ReasLib.LinearAlgebra.Matrix.OrthogonalGroup
public import ReasLib.Data.Fin.Rearrangement
public import ReasLib.Analysis.FunctionSymmetry.PermutationSymmetry
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith

/-!
# Singular value decompositions of real rectangular matrices

Every real rectangular matrix has a singular value decomposition with
orthogonal left and right factors and its ordered singular values on the
rectangular diagonal. The singular values of a general rectangular diagonal
matrix are the decreasing rearrangement of the absolute diagonal entries.

The module describes how orthogonal factors act on these decompositions and
how to permute and change signs on the rectangular diagonal. It also
characterizes rectangular diagonal matrices by invariance under paired row and
column sign flips.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 7.
-/

@[expose] public section

open scoped BigOperators Matrix

noncomputable section

namespace Matrix

variable {m n : ℕ}

/-- Realize the rectangular diagonal profile in the orthogonal bases `U` and `V`. -/
def orthogonalRectangularDiagonal
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ) :
    (Fin (min m n) → ℝ) → Matrix (Fin m) (Fin n) ℝ :=
  fun x ↦
    (U : Matrix (Fin m) (Fin m) ℝ) * rectangularDiagonal (m := m) (n := n) x *
      ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ)

/-- The realization of a profile `x` in orthogonal bases is the product
`U * rectangularDiagonal x * Vᵀ`. -/
@[simp] theorem orthogonalRectangularDiagonal_apply
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : Fin (min m n) → ℝ) :
    orthogonalRectangularDiagonal U V x =
      (U : Matrix (Fin m) (Fin m) ℝ) * rectangularDiagonal (m := m) (n := n) x *
        ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
  -- This is the defining evaluation rule for the orthogonal lift of the diagonal profile.
  rfl

/-- Squaring a nonnegative antitone profile and padding it with zeros to length `n`
preserves antitonicity. -/
theorem squaredProfile_antitone (x : Fin (min m n) → ℝ)
    (hx_nonneg : ∀ i, 0 ≤ x i) (hx_antitone : Antitone x) :
    Antitone (fun j : Fin n ↦ if h : j.1 < min m n then x ⟨j.1, h⟩ ^ 2 else 0) := by
  -- Compare either two genuine diagonal entries or a diagonal entry with the zero tail.
  intro i j hij
  by_cases hi : i.1 < min m n
  · by_cases hj : j.1 < min m n
    · have hxj : 0 ≤ x ⟨j.1, hj⟩ := hx_nonneg _
      have hle : x ⟨j.1, hj⟩ ≤ x ⟨i.1, hi⟩ := hx_antitone (by simpa using hij)
      have hsquare : x ⟨j.1, hj⟩ ^ 2 ≤ x ⟨i.1, hi⟩ ^ 2 := pow_le_pow_left₀ hxj hle 2
      simpa only [hi, hj] using! hsquare
    · have hxi : 0 ≤ x ⟨i.1, hi⟩ := hx_nonneg _
      simpa only [hi, hj] using! sq_nonneg (x ⟨i.1, hi⟩)
  · have hj : ¬ j.1 < min m n := by
      intro hj
      exact hi (lt_of_le_of_lt (show i.1 ≤ j.1 by simpa using hij) hj)
    simp [hi, hj]

/-- A nonnegative antitone profile is the ordered singular-value vector of its
rectangular diagonal matrix. -/
theorem singularValues_rectangularDiagonal
    (x : Fin (min m n) → ℝ) (hx_nonneg : ∀ i, 0 ≤ x i) (hx_antitone : Antitone x) :
    singular_value_function (rectangularDiagonal (m := m) (n := n) x) = x := by
  let y : Fin n → ℝ := fun j ↦ if h : j.1 < min m n then x ⟨j.1, h⟩ ^ 2 else 0
  have hgram : (rectangularDiagonal (m := m) (n := n) x)ᴴ * rectangularDiagonal (m := m) (n := n) x = Matrix.diagonal y := by
    -- The Gram matrix is diagonal with squared diagonal entries and a zero tail.
    simpa [y] using rectangularDiagonal_gram (m := m) (n := n) x
  have hy_antitone : Antitone y :=
    squaredProfile_antitone (m := m) (n := n) x hx_nonneg hx_antitone
  have hy_hermitian : (Matrix.diagonal y).IsHermitian := by
    simp
  have hdiag_eigs :
      ((Matrix.isSymmetric_toEuclideanLin_iff).2 hy_hermitian).eigenvalues finrank_euclideanSpace =
        fun j : Fin (Fintype.card (Fin n)) ↦ y (Fin.cast (by simp) j) := by
    -- The ordered eigenvalues of the diagonal Gram matrix are exactly its diagonal entries.
    simpa [Matrix.IsHermitian.eigenvalues₀] using
      diagonal_eigenvalues_zero_indexed_of_antitone (n := n) y hy_antitone
  ext i
  have hi_n : (i : ℕ) < n := lt_of_lt_of_le i.2 (Nat.min_le_right _ _)
  have hsquare : (singular_value_function (rectangularDiagonal (m := m) (n := n) x) i) ^ 2 = x i ^ 2 := by
    have hgram' : (rectangularDiagonal (m := m) (n := n) x)ᵀ * rectangularDiagonal (m := m) (n := n) x = Matrix.diagonal y := by
      simpa using hgram
    have hcomp :
        LinearMap.adjoint (Matrix.toEuclideanLin (rectangularDiagonal (m := m) (n := n) x)) ∘ₗ
            Matrix.toEuclideanLin (rectangularDiagonal (m := m) (n := n) x) =
          Matrix.toEuclideanLin (Matrix.diagonal y) := by
      -- Translate the Gram matrix identity from matrices to Euclidean linear maps.
      rw [show LinearMap.adjoint (Matrix.toEuclideanLin (rectangularDiagonal (m := m) (n := n) x)) =
          Matrix.toEuclideanLin ((rectangularDiagonal (m := m) (n := n) x)ᴴ) by
        simpa using
          (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := rectangularDiagonal (m := m) (n := n) x)).symm]
      ext v j
      simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hgram'] using
        congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ (M *ᵥ v.ofLp) j) hgram'
    have hsq :
        (Matrix.toEuclideanLin (rectangularDiagonal (m := m) (n := n) x)).singularValues i ^ 2 =
          ((Matrix.isSymmetric_toEuclideanLin_iff).2 hy_hermitian).eigenvalues
            finrank_euclideanSpace ⟨i.1, by simpa using hi_n⟩ := by
      -- Singular values are the square roots of the ordered eigenvalues of the Gram operator.
      simpa [hcomp] using
        (LinearMap.sq_singularValues_of_lt
          (T := Matrix.toEuclideanLin (rectangularDiagonal (m := m) (n := n) x))
          (hn := finrank_euclideanSpace) (i := i.1) (by simpa using hi_n))
    rw [singular_value_function_apply]
    rw [hsq, hdiag_eigs]
    have hyi : y ⟨i.1, by simpa using hi_n⟩ = x i ^ 2 := by
      dsimp [y]
      rw [ite_eq_left i.2]
    simpa [hyi]
  have hσ_nonneg : 0 ≤ singular_value_function (rectangularDiagonal (m := m) (n := n) x) i :=
    singular_value_function_nonneg (rectangularDiagonal (m := m) (n := n) x) i
  have hx_i_nonneg : 0 ≤ x i := hx_nonneg i
  -- Nonnegative numbers with the same square are equal.
  nlinarith

end Matrix

/-- The ordered singular-value diagonal of `Y` is the rectangular diagonal with profile
`singular_value_function Y`. -/
theorem singular_value_diagonal_matrix_eq {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℝ) :
    singular_value_diagonal_matrix Y = Matrix.rectangularDiagonal (singular_value_function Y) :=
  rfl

namespace Matrix

variable {m n : ℕ}

/-- Every real rectangular matrix has a decomposition in orthogonal bases with its
ordered singular values on the common diagonal. -/
lemma exists_orthogonal_svd
    (Y : Matrix (Fin m) (Fin n) ℝ) :
    ∃ U : Matrix.orthogonalGroup (Fin m) ℝ,
      ∃ V : Matrix.orthogonalGroup (Fin n) ℝ,
        Y = orthogonalRectangularDiagonal U V (singular_value_function Y) := by
  have hself :
      Matrix.trace (Yᵀ * Y) =
        dotProduct (singular_value_function Y) (singular_value_function Y) :=
    trace_transpose_mul_eq_dotProduct_singular_value_function Y
  rcases
      (von_neumann_trace_inequality_eq_iff Y Y).1 hself with
    ⟨U, V, hY, _⟩
  refine ⟨U, V, ?_⟩
  -- Equality in the self-pairing case gives the ordered singular-value decomposition of `Y`.
  calc
    Y = (U : Matrix (Fin m) (Fin m) ℝ) * singular_value_diagonal_matrix Y *
          ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ) := hY
    _ = orthogonalRectangularDiagonal U V (singular_value_function Y) := by
          rw [orthogonalRectangularDiagonal_apply,
            singular_value_diagonal_matrix_eq]

/-- The rectangular diagonal realization of a nonnegative antitone profile in any
two orthogonal bases has that profile as its ordered singular values. -/
lemma singularValues_orthogonalRectangularDiagonal
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : Fin (min m n) → ℝ) (hx_nonneg : ∀ i, 0 ≤ x i) (hx_antitone : Antitone x) :
    singular_value_function (orthogonalRectangularDiagonal U V x) = x := by
  let y : Fin n → ℝ := fun j ↦ if h : j.1 < min m n then x ⟨j.1, h⟩ ^ 2 else 0
  let Z : Matrix (Fin m) (Fin n) ℝ := orthogonalRectangularDiagonal U V x
  let A : Matrix (Fin n) (Fin n) ℝ :=
    (V : Matrix (Fin n) (Fin n) ℝ) *
      (Matrix.diagonal y * ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ))
  have hDx :
      (rectangularDiagonal (m := m) (n := n) x)ᵀ * rectangularDiagonal (m := m) (n := n) x = Matrix.diagonal y := by
    -- The rectangular diagonal Gram matrix is the diagonal matrix of squared entries.
    simpa [y] using
      rectangularDiagonal_gram (m := m) (n := n) x
  have hU :
      ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * (U : Matrix (Fin m) (Fin m) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (A := (U : Matrix (Fin m) (Fin m) ℝ)) (R := ℝ)).1 U.2
  have hZgram :
      Zᵀ * Z = A := by
    -- Cancel the left orthogonal factor to compute the Gram matrix.
    calc
      Zᵀ * Z
        = ((V : Matrix (Fin n) (Fin n) ℝ) * (rectangularDiagonal (m := m) (n := n) x)ᵀ *
            ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ)) *
            ((U : Matrix (Fin m) (Fin m) ℝ) * rectangularDiagonal (m := m) (n := n) x *
              ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ)) := by
              simp [Z, orthogonalRectangularDiagonal_apply, Matrix.transpose_mul,
                Matrix.mul_assoc]
      _ = (V : Matrix (Fin n) (Fin n) ℝ) *
            (((rectangularDiagonal (m := m) (n := n) x)ᵀ * ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ)) *
              ((U : Matrix (Fin m) (Fin m) ℝ) * rectangularDiagonal (m := m) (n := n) x)) *
            ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
              simp [Matrix.mul_assoc]
      _ = (V : Matrix (Fin n) (Fin n) ℝ) *
            ((rectangularDiagonal (m := m) (n := n) x)ᵀ *
              (((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) *
                ((U : Matrix (Fin m) (Fin m) ℝ) * rectangularDiagonal (m := m) (n := n) x))) *
            ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
              simp [Matrix.mul_assoc]
      _ = (V : Matrix (Fin n) (Fin n) ℝ) *
            ((rectangularDiagonal (m := m) (n := n) x)ᵀ *
              ((((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * (U : Matrix (Fin m) (Fin m) ℝ)) *
                rectangularDiagonal (m := m) (n := n) x)) *
            ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
              simp [Matrix.mul_assoc]
      _ = (V : Matrix (Fin n) (Fin n) ℝ) *
            (((rectangularDiagonal (m := m) (n := n) x)ᵀ * rectangularDiagonal (m := m) (n := n) x)) *
            ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
              rw [hU]
              simp [Matrix.mul_assoc]
      _ = A := by
              simp [A, hDx, Matrix.mul_assoc]
  have hy_antitone : Antitone y :=
    squaredProfile_antitone (m := m) (n := n) x hx_nonneg hx_antitone
  have hA : A.IsHermitian := by
    -- Orthogonal conjugation preserves symmetry of the diagonal Gram matrix.
    rw [Matrix.IsHermitian]
    simp [A, Matrix.transpose_mul, Matrix.mul_assoc]
  have hD : (Matrix.diagonal y).IsHermitian := by
    simp
  have hchar : Matrix.charpoly A = Matrix.charpoly (Matrix.diagonal y) := by
    -- The Gram matrix is orthogonally conjugate to the diagonal model.
    have hV : ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ) * (V : Matrix (Fin n) (Fin n) ℝ) = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 V.2
    simpa [A, Matrix.mul_assoc] using
      _root_.orthogonal_conjugate_diagonal_charpoly_eq y (V : Matrix (Fin n) (Fin n) ℝ)ᵀ
        (by simpa using hV)
  have hA_eigenvalues₀ :
      hA.eigenvalues₀ = fun j : Fin (Fintype.card (Fin n)) ↦ y (Fin.cast (by simp) j) := by
    have heig0 : hA.eigenvalues₀ = hD.eigenvalues₀ := by
      -- The ordered Hermitian spectrum depends only on the characteristic polynomial.
      simp_rw [← List.ofFn_inj, ← hA.sort_roots_charpoly_eq_eigenvalues₀,
        ← hD.sort_roots_charpoly_eq_eigenvalues₀, hchar]
    have hdiag :
        hD.eigenvalues₀ = fun j : Fin (Fintype.card (Fin n)) ↦ y (Fin.cast (by simp) j) := by
      simpa [Matrix.IsHermitian.eigenvalues₀] using
        diagonal_eigenvalues_zero_indexed_of_antitone (n := n) y hy_antitone
    exact heig0.trans hdiag
  have hA_eigenvalues :
      ((Matrix.isSymmetric_toEuclideanLin_iff).2 hA).eigenvalues finrank_euclideanSpace =
        fun j : Fin (Fintype.card (Fin n)) ↦ y (Fin.cast (by simp) j) := by
    -- Transfer the zero-indexed Hermitian eigenvalue description to the Euclidean-linear-map API.
    simpa [Matrix.IsHermitian.eigenvalues₀] using hA_eigenvalues₀
  ext i
  have hi_n : (i : ℕ) < n := lt_of_lt_of_le i.2 (Nat.min_le_right _ _)
  have hsquare : (singular_value_function Z i) ^ 2 = x i ^ 2 := by
    have hcomp :
        LinearMap.adjoint (Matrix.toEuclideanLin Z) ∘ₗ Matrix.toEuclideanLin Z =
          Matrix.toEuclideanLin A := by
      -- Translate the matrix Gram identity to the Euclidean linear map `Z.toEuclideanLin`.
      rw [show LinearMap.adjoint (Matrix.toEuclideanLin Z) = Matrix.toEuclideanLin (Zᵀ) by
        simpa using (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := Z)).symm]
      ext v j
      simpa [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, A] using
        congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ (M *ᵥ v.ofLp) j) hZgram
    have hsq :
        (Matrix.toEuclideanLin Z).singularValues i ^ 2 =
          ((Matrix.isSymmetric_toEuclideanLin_iff).2 hA).eigenvalues
            finrank_euclideanSpace ⟨i.1, by simpa using hi_n⟩ := by
      -- Singular values are square roots of the ordered Gram eigenvalues.
      simpa [hcomp] using
        (LinearMap.sq_singularValues_of_lt
          (T := Matrix.toEuclideanLin Z)
          (hn := finrank_euclideanSpace) (i := i.1) (by simpa using hi_n))
    rw [singular_value_function_apply]
    rw [hsq, hA_eigenvalues]
    have hyi : y ⟨i.1, by simpa using hi_n⟩ = x i ^ 2 := by
      dsimp [y]
      rw [ite_eq_left i.2]
    simpa [hyi]
  have hσ_nonneg : 0 ≤ singular_value_function Z i := singular_value_function_nonneg Z i
  have hx_i_nonneg : 0 ≤ x i := hx_nonneg i
  -- Nonnegative numbers with the same square are equal.
  nlinarith

/-- If `Y` is realized from its ordered singular values in the bases `U` and `V`, the
trace pairing with the realization of a nonnegative antitone profile `x` in the same bases
is the dot product of `x` and the singular values of `Y`. -/
lemma trace_orthogonalRectangularDiagonal_pair
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ) (Y : Matrix (Fin m) (Fin n) ℝ)
    (hY : Y = orthogonalRectangularDiagonal U V (singular_value_function Y))
    (x : Fin (min m n) → ℝ) (hx_nonneg : ∀ i, 0 ≤ x i) (hx_antitone : Antitone x) :
    Matrix.trace ((orthogonalRectangularDiagonal U V x)ᵀ * Y) =
      dotProduct x (singular_value_function Y) := by
  have hV :
      ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ) * (V : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (A := (V : Matrix (Fin n) (Fin n) ℝ)) (R := ℝ)).1 V.2
  have hU :
      ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) * (U : Matrix (Fin m) (Fin m) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (A := (U : Matrix (Fin m) (Fin m) ℝ)) (R := ℝ)).1 U.2
  have hxσ :
      singular_value_function (rectangularDiagonal (m := m) (n := n) x) = x :=
    singularValues_rectangularDiagonal (m := m) (n := n)
      x hx_nonneg hx_antitone
  have hσYdiag :
      singular_value_function (rectangularDiagonal (m := m) (n := n) (singular_value_function Y)) =
        singular_value_function Y := by
    -- The singular values of the diagonal model of `σ(Y)` are exactly `σ(Y)` again.
    exact singularValues_rectangularDiagonal (m := m) (n := n)
      (singular_value_function Y) (singular_value_function_nonneg Y)
      (singular_value_function_antitone Y)
  have hDx :
      singular_value_diagonal_matrix (rectangularDiagonal (m := m) (n := n) x) =
        rectangularDiagonal (m := m) (n := n) x := by
    -- Rewrite the imported singular-value diagonal through the already identified profile `x`.
    simpa [hxσ] using
      singular_value_diagonal_matrix_eq
        (rectangularDiagonal (m := m) (n := n) x)
  have hDY :
      singular_value_diagonal_matrix (rectangularDiagonal (m := m) (n := n) (singular_value_function Y)) =
        rectangularDiagonal (m := m) (n := n) (singular_value_function Y) := by
    -- The same identification applies to the diagonal model of `σ(Y)`.
    simpa [hσYdiag] using
      singular_value_diagonal_matrix_eq
        (rectangularDiagonal (m := m) (n := n) (singular_value_function Y))
  have hdiag :
      Matrix.trace
          ((rectangularDiagonal (m := m) (n := n) x)ᵀ *
            rectangularDiagonal (m := m) (n := n) (singular_value_function Y)) =
        dotProduct x (singular_value_function Y) := by
    -- The diagonal pairing is exactly the trace formula for singular-value diagonals.
    calc
      Matrix.trace
          ((rectangularDiagonal (m := m) (n := n) x)ᵀ *
            rectangularDiagonal (m := m) (n := n) (singular_value_function Y))
        = Matrix.trace
            ((singular_value_diagonal_matrix (rectangularDiagonal (m := m) (n := n) x))ᵀ *
              singular_value_diagonal_matrix
                (rectangularDiagonal (m := m) (n := n) (singular_value_function Y))) := by
                  rw [hDx, hDY]
      _ = dotProduct
            (singular_value_function (rectangularDiagonal (m := m) (n := n) x))
            (singular_value_function
              (rectangularDiagonal (m := m) (n := n) (singular_value_function Y))) := by
            exact trace_singular_value_diagonal_matrix_transpose_mul
              (rectangularDiagonal (m := m) (n := n) x)
              (rectangularDiagonal (m := m) (n := n) (singular_value_function Y))
      _ = dotProduct x (singular_value_function Y) := by
            rw [hxσ, hσYdiag]
  have hprod :
      ((orthogonalRectangularDiagonal U V x)ᵀ *
          orthogonalRectangularDiagonal U V (singular_value_function Y)) =
        (V : Matrix (Fin n) (Fin n) ℝ) *
          (((rectangularDiagonal (m := m) (n := n) x)ᵀ) *
            rectangularDiagonal (m := m) (n := n) (singular_value_function Y)) *
          ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
    -- After transposing the left factor, the common orthogonal matrices cancel to the diagonal core.
    calc
      ((orthogonalRectangularDiagonal U V x)ᵀ *
          orthogonalRectangularDiagonal U V (singular_value_function Y))
        = ((V : Matrix (Fin n) (Fin n) ℝ) * (rectangularDiagonal (m := m) (n := n) x)ᵀ *
            ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ)) *
            ((U : Matrix (Fin m) (Fin m) ℝ) *
              rectangularDiagonal (m := m) (n := n) (singular_value_function Y) *
              ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ)) := by
              simp [orthogonalRectangularDiagonal_apply, Matrix.transpose_mul,
                Matrix.mul_assoc]
      _ = (V : Matrix (Fin n) (Fin n) ℝ) *
            ((rectangularDiagonal (m := m) (n := n) x)ᵀ *
              (((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) *
                ((U : Matrix (Fin m) (Fin m) ℝ) *
                  rectangularDiagonal (m := m) (n := n) (singular_value_function Y)))) *
            ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
              simp [Matrix.mul_assoc]
      _ = (V : Matrix (Fin n) (Fin n) ℝ) *
            (((rectangularDiagonal (m := m) (n := n) x)ᵀ) *
              rectangularDiagonal (m := m) (n := n) (singular_value_function Y)) *
            ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
              rw [show
                  ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) *
                      ((U : Matrix (Fin m) (Fin m) ℝ) *
                        rectangularDiagonal (m := m) (n := n) (singular_value_function Y)) =
                    (((U : Matrix (Fin m) (Fin m) ℝ)ᵀ) *
                      (U : Matrix (Fin m) (Fin m) ℝ)) *
                      rectangularDiagonal (m := m) (n := n) (singular_value_function Y) by
                    simp [Matrix.mul_assoc]]
              rw [hU]
              simp [Matrix.mul_assoc]
  -- Substitute the ordered singular-value decomposition of `Y`, then cycle the trace past `V`.
  calc
    Matrix.trace ((orthogonalRectangularDiagonal U V x)ᵀ * Y)
      = Matrix.trace
          ((orthogonalRectangularDiagonal U V x)ᵀ *
            orthogonalRectangularDiagonal U V (singular_value_function Y)) := by
              conv_lhs => rw [hY]
    _ = Matrix.trace
          ((V : Matrix (Fin n) (Fin n) ℝ) *
            (((rectangularDiagonal (m := m) (n := n) x)ᵀ) *
              rectangularDiagonal (m := m) (n := n) (singular_value_function Y)) *
            ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ)) := by
              rw [hprod]
    _ = Matrix.trace
          (((rectangularDiagonal (m := m) (n := n) x)ᵀ) *
            rectangularDiagonal (m := m) (n := n) (singular_value_function Y)) := by
          rw [show
              (V : Matrix (Fin n) (Fin n) ℝ) *
                  (((rectangularDiagonal (m := m) (n := n) x)ᵀ) *
                    rectangularDiagonal (m := m) (n := n) (singular_value_function Y)) *
                  ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ) =
                ((V : Matrix (Fin n) (Fin n) ℝ) *
                    (((rectangularDiagonal (m := m) (n := n) x)ᵀ) *
                      rectangularDiagonal (m := m) (n := n) (singular_value_function Y))) *
                  ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ) by
                simp [Matrix.mul_assoc]]
          rw [Matrix.trace_mul_cycle
            (V : Matrix (Fin n) (Fin n) ℝ)
            ((((rectangularDiagonal (m := m) (n := n) x)ᵀ) *
              rectangularDiagonal (m := m) (n := n) (singular_value_function Y)))
            ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ)]
          simp [hV, Matrix.mul_assoc]
    _ = dotProduct x (singular_value_function Y) := hdiag

/-- Extend the sign pattern by `1` outside the common diagonal block on
the row index set. -/
def rectangularSignPattern
    (x : Fin (min m n) → ℝ) : Fin m → ℝ :=
  fun i ↦
    if h : i.1 < min m n then
      sign_pattern x ⟨i.1, h⟩
    else 1

/-- The rectangularly extended sign pattern defines an orthogonal row
matrix. -/
noncomputable def rectangularSignOrthogonal
    (x : Fin (min m n) → ℝ) : Matrix.orthogonalGroup (Fin m) ℝ := by
  let s : Fin m → ℝ := rectangularSignPattern (m := m) (n := n) x
  have hsq : ∀ i : Fin m, s i * s i = 1 := by
    intro i
    by_cases hi : i.1 < min m n
    · have hcoord : sign_pattern x ⟨i.1, hi⟩ * sign_pattern x ⟨i.1, hi⟩ = 1 := by
        -- Coordinates inside the common block still have sign `±1`.
        by_cases hneg : x ⟨i.1, hi⟩ < 0
        · simp [sign_pattern, hneg]
        · simp [sign_pattern, hneg]
      simpa [s, rectangularSignPattern, hi] using hcoord
    · -- Outside the common block, the extension is the identity sign.
      simp [s, rectangularSignPattern, hi]
  exact Matrix.diagonalOrthogonalOfSqEqOne s hsq

/-- Extending the same permutation to the row and column index sets
acts on the rectangular diagonal profile entrywise by the original permutation on the common
diagonal block. -/
private lemma rectangularDiagonal_perm_extension_apply
    (σ : Equiv.Perm (Fin (min m n))) (z : Fin (min m n) → ℝ) (i : Fin m) (j : Fin n) :
    let σm : Equiv.Perm (Fin m) :=
      σ.viaFintypeEmbedding (Fin.castLEEmb (Nat.min_le_left m n))
    let σn : Equiv.Perm (Fin n) :=
      σ.viaFintypeEmbedding (Fin.castLEEmb (Nat.min_le_right m n))
    (orthogonalRectangularDiagonal
        (permutationOrthogonalMatrix σm) (permutationOrthogonalMatrix σn) z) i j =
      if h : i.1 = j.1 then z (σ ⟨i.1, Nat.lt_min.mpr ⟨i.2, h ▸ j.2⟩⟩) else 0 := by
  let σm : Equiv.Perm (Fin m) :=
    σ.viaFintypeEmbedding (Fin.castLEEmb (Nat.min_le_left m n))
  let σn : Equiv.Perm (Fin n) :=
    σ.viaFintypeEmbedding (Fin.castLEEmb (Nat.min_le_right m n))
  have hentry :
      (orthogonalRectangularDiagonal
          (permutationOrthogonalMatrix σm) (permutationOrthogonalMatrix σn) z) i j =
        rectangularDiagonal z (σm i) (σn j) := by
    have hleft :
        ∀ x : Fin n,
          ((((permutationOrthogonalMatrix σm : Matrix.orthogonalGroup (Fin m) ℝ) :
              Matrix (Fin m) (Fin m) ℝ) * rectangularDiagonal z) i x) =
            rectangularDiagonal z (σm i) x := by
      intro x
      -- Left multiplication by the extended row permutation just reindexes the row coordinate.
      exact congrFun
        (Matrix.permMatrix_mulVec (R := ℝ) (σ := σm)
          (v := fun k : Fin m ↦ rectangularDiagonal z k x)) i
    have htranspose :
        (((permutationOrthogonalMatrix σn : Matrix.orthogonalGroup (Fin n) ℝ) :
            Matrix (Fin n) (Fin n) ℝ)ᵀ) =
          ((σn⁻¹).permMatrix ℝ) := by
      -- The transpose of a permutation matrix is the permutation matrix of the inverse.
      simpa [permutationOrthogonalMatrix] using
        (Matrix.transpose_permMatrix (R := ℝ) (σ := σn))
    have hright :=
      congrFun
        (Matrix.vecMul_permMatrix (R := ℝ) (σ := σn⁻¹)
          (v := fun x : Fin n ↦ rectangularDiagonal z (σm i) x)) j
    -- After normalizing the transpose, the right multiplication is exactly the row action
    -- of the inverse permutation matrix.
    calc
      (orthogonalRectangularDiagonal
          (permutationOrthogonalMatrix σm) (permutationOrthogonalMatrix σn) z) i j =
          ((fun x : Fin n ↦ rectangularDiagonal z (σm i) x) ᵥ*
            ((σn⁻¹).permMatrix ℝ)) j := by
              rw [orthogonalRectangularDiagonal_apply, Matrix.mul_apply, htranspose]
              simp_rw [hleft]
              rfl
      _ = rectangularDiagonal z (σm i) (σn j) := by
            simpa [Matrix.vecMul, dotProduct] using! hright
  have hmain :
      (orthogonalRectangularDiagonal
          (permutationOrthogonalMatrix σm) (permutationOrthogonalMatrix σn) z) i j =
        if h : i.1 = j.1 then z (σ ⟨i.1, Nat.lt_min.mpr ⟨i.2, h ▸ j.2⟩⟩) else 0 := by
    calc
      (orthogonalRectangularDiagonal
          (permutationOrthogonalMatrix σm) (permutationOrthogonalMatrix σn) z) i j =
          rectangularDiagonal z (σm i) (σn j) := hentry
      _ = if h : i.1 = j.1 then z (σ ⟨i.1, Nat.lt_min.mpr ⟨i.2, h ▸ j.2⟩⟩) else 0 := by
            by_cases hij : i.1 = j.1
            · have hi : i.1 < min m n := Nat.lt_min.mpr ⟨i.2, hij ▸ j.2⟩
              have hj : j.1 < min m n := by
                simpa [hij] using hi
              let eL : Fin (min m n) ↪ Fin m := Fin.castLEEmb (Nat.min_le_left m n)
              let eR : Fin (min m n) ↪ Fin n := Fin.castLEEmb (Nat.min_le_right m n)
              have hσm : σm i = eL (σ ⟨i.1, hi⟩) := by
                have hi_cast : eL ⟨i.1, hi⟩ = i := by
                  ext
                  rfl
                -- Inside the common block, the row extension agrees with the original permutation.
                simpa [σm, eL, hi_cast] using
                  (Equiv.Perm.viaFintypeEmbedding_apply_image
                    (e := σ) (f := eL) ⟨i.1, hi⟩)
              have hσn : σn j = eR (σ ⟨j.1, hj⟩) := by
                have hj_cast : eR ⟨j.1, hj⟩ = j := by
                  ext
                  rfl
                -- Inside the common block, the column extension agrees with the same original
                -- permutation.
                simpa [σn, eR, hj_cast] using
                  (Equiv.Perm.viaFintypeEmbedding_apply_image
                    (e := σ) (f := eR) ⟨j.1, hj⟩)
              have hσn' : σn j = eR (σ ⟨i.1, hi⟩) := by
                simpa [hij] using hσn
              -- On the common diagonal block, both extensions hit the same permuted coordinate.
              rw [rectangularDiagonal_apply]
              simpa [eL, eR, hij, hσm, hσn']
            · by_cases hi : i.1 < min m n
              · by_cases hj : j.1 < min m n
                · let eL : Fin (min m n) ↪ Fin m := Fin.castLEEmb (Nat.min_le_left m n)
                  let eR : Fin (min m n) ↪ Fin n := Fin.castLEEmb (Nat.min_le_right m n)
                  have hσm : σm i = eL (σ ⟨i.1, hi⟩) := by
                    have hi_cast : eL ⟨i.1, hi⟩ = i := by
                      ext
                      rfl
                    -- Both indices lie in the common block, so each extension is again the
                    -- original permutation on that block.
                    simpa [σm, eL, hi_cast] using
                      (Equiv.Perm.viaFintypeEmbedding_apply_image
                        (e := σ) (f := eL) ⟨i.1, hi⟩)
                  have hσn : σn j = eR (σ ⟨j.1, hj⟩) := by
                    have hj_cast : eR ⟨j.1, hj⟩ = j := by
                      ext
                      rfl
                    simpa [σn, eR, hj_cast] using
                      (Equiv.Perm.viaFintypeEmbedding_apply_image
                        (e := σ) (f := eR) ⟨j.1, hj⟩)
                  have hNe : (σ ⟨i.1, hi⟩).1 ≠ (σ ⟨j.1, hj⟩).1 := by
                    intro hEq
                    apply hij
                    exact congrArg Fin.val (σ.injective (Fin.ext hEq))
                  -- Different diagonal coordinates remain different after applying the same
                  -- permutation.
                  rw [hσm, hσn, rectangularDiagonal_apply]
                  simp [eL, eR, hNe, hij]
                · let eL : Fin (min m n) ↪ Fin m := Fin.castLEEmb (Nat.min_le_left m n)
                  let eR : Fin (min m n) ↪ Fin n := Fin.castLEEmb (Nat.min_le_right m n)
                  have hσm : σm i = eL (σ ⟨i.1, hi⟩) := by
                    have hi_cast : eL ⟨i.1, hi⟩ = i := by
                      ext
                      rfl
                    -- The row index is still in range, so the extension acts by `σ`.
                    simpa [σm, eL, hi_cast] using
                      (Equiv.Perm.viaFintypeEmbedding_apply_image
                        (e := σ) (f := eL) ⟨i.1, hi⟩)
                  have hσn : σn j = j := by
                    apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
                    intro hjRange
                    rcases hjRange with ⟨a, ha⟩
                    have haj : a.1 = j.1 := by
                      simpa [eR] using congrArg Fin.val ha
                    exact hj (haj ▸ a.2)
                  have hNe : (σ ⟨i.1, hi⟩).1 ≠ j.1 := by
                    intro hEq
                    exact hj (hEq ▸ (σ ⟨i.1, hi⟩).2)
                  -- A common-block row cannot land on an out-of-range column index.
                  rw [hσm, hσn, rectangularDiagonal_apply]
                  simp [eL, hNe, hij]
              · by_cases hj : j.1 < min m n
                · let eL : Fin (min m n) ↪ Fin m := Fin.castLEEmb (Nat.min_le_left m n)
                  let eR : Fin (min m n) ↪ Fin n := Fin.castLEEmb (Nat.min_le_right m n)
                  have hσm : σm i = i := by
                    apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
                    intro hiRange
                    rcases hiRange with ⟨a, ha⟩
                    have hai : a.1 = i.1 := by
                      simpa [eL] using congrArg Fin.val ha
                    exact hi (hai ▸ a.2)
                  have hσn : σn j = eR (σ ⟨j.1, hj⟩) := by
                    have hj_cast : eR ⟨j.1, hj⟩ = j := by
                      ext
                      rfl
                    -- The column index is still in range, so the extension acts by `σ`.
                    simpa [σn, eR, hj_cast] using
                      (Equiv.Perm.viaFintypeEmbedding_apply_image
                        (e := σ) (f := eR) ⟨j.1, hj⟩)
                  have hNe : i.1 ≠ (σ ⟨j.1, hj⟩).1 := by
                    intro hEq
                    exact hi (hEq ▸ (σ ⟨j.1, hj⟩).2)
                  -- Symmetrically, an out-of-range row cannot meet a common-block column on the
                  -- diagonal.
                  rw [hσm, hσn, rectangularDiagonal_apply]
                  simp [eR, hNe, hij]
                · let eL : Fin (min m n) ↪ Fin m := Fin.castLEEmb (Nat.min_le_left m n)
                  let eR : Fin (min m n) ↪ Fin n := Fin.castLEEmb (Nat.min_le_right m n)
                  have hσm : σm i = i := by
                    apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
                    intro hiRange
                    rcases hiRange with ⟨a, ha⟩
                    have hai : a.1 = i.1 := by
                      simpa [eL] using congrArg Fin.val ha
                    exact hi (hai ▸ a.2)
                  have hσn : σn j = j := by
                    apply Equiv.Perm.viaFintypeEmbedding_apply_notMem_range
                    intro hjRange
                    rcases hjRange with ⟨a, ha⟩
                    have haj : a.1 = j.1 := by
                      simpa [eR] using congrArg Fin.val ha
                    exact hj (haj ▸ a.2)
                  -- Outside the common block, both extensions are the identity, so the
                  -- off-diagonal condition is unchanged.
                  rw [hσm, hσn, rectangularDiagonal_apply]
                  simp [hij]
  simpa [σm, σn] using hmain

/-- Extending the same permutation to the row and column index sets
reindexes the rectangular diagonal profile by that permutation. -/
lemma rectangularDiagonal_perm_extension_eq
    (σ : Equiv.Perm (Fin (min m n))) (z : Fin (min m n) → ℝ) :
    let σm : Equiv.Perm (Fin m) :=
      σ.viaFintypeEmbedding (Fin.castLEEmb (Nat.min_le_left m n))
    let σn : Equiv.Perm (Fin n) :=
      σ.viaFintypeEmbedding (Fin.castLEEmb (Nat.min_le_right m n))
    orthogonalRectangularDiagonal
        (permutationOrthogonalMatrix σm) (permutationOrthogonalMatrix σn) z =
      rectangularDiagonal (z ∘ σ) := by
  let σm : Equiv.Perm (Fin m) :=
    σ.viaFintypeEmbedding (Fin.castLEEmb (Nat.min_le_left m n))
  let σn : Equiv.Perm (Fin n) :=
    σ.viaFintypeEmbedding (Fin.castLEEmb (Nat.min_le_right m n))
  ext i j
  -- The explicit entrywise owner matches the defining formula of the reindexed diagonal profile.
  simpa [σm, σn, rectangularDiagonal_apply] using
    rectangularDiagonal_perm_extension_apply (m := m) (n := n) σ z i j

/-- The rectangularly extended sign matrix restores the signs of the
diagonal profile while leaving the column factor trivial. -/
lemma rectangularDiagonal_left_sign_eq
    (x : Fin (min m n) → ℝ) :
    orthogonalRectangularDiagonal (rectangularSignOrthogonal (m := m) (n := n) x) 1
        (fun i ↦ |x i|) =
      rectangularDiagonal x := by
  -- Evaluate the row-sign orthogonal map entrywise and separate the diagonal and off-diagonal
  -- cases of the rectangular profile.
  ext i j
  by_cases hij : i.1 = j.1
  · have hj_m : j.1 < m := hij ▸ i.2
    -- On the common diagonal block, the sign matrix contributes exactly `sign_pattern x i`.
    simp [orthogonalRectangularDiagonal_apply, rectangularDiagonal_apply,
      rectangularSignOrthogonal, diagonalOrthogonalOfSqEqOne_coe, rectangularSignPattern, hij, hj_m, sign_pattern_mul_abs]
  · -- Off the common diagonal block, both the raw profile and its signed version vanish.
    simp [orthogonalRectangularDiagonal_apply, rectangularDiagonal_apply,
      rectangularSignOrthogonal, diagonalOrthogonalOfSqEqOne_coe, rectangularSignPattern, hij]

/-- The raw rectangular diagonal profile is an orthogonal image of the
canonical sorted absolute-value profile `|x|↓`. -/
lemma rectangularDiagonal_eq_orthogonalMap_abs_descending
    (x : Fin (min m n) → ℝ) :
    ∃ U : Matrix.orthogonalGroup (Fin m) ℝ,
      ∃ V : Matrix.orthogonalGroup (Fin n) ℝ,
        rectangularDiagonal x =
          orthogonalRectangularDiagonal U V
            (Function.descendingRearrangement (fun i ↦ |x i|)) := by
  let τ : Equiv.Perm (Fin (min m n)) :=
    (Tuple.sort (fun i ↦ |x i|) * Fin.revPerm).symm
  let xdesc : Fin (min m n) → ℝ :=
    Function.descendingRearrangement (fun i ↦ |x i|)
  let σm : Equiv.Perm (Fin m) :=
    τ.viaFintypeEmbedding (Fin.castLEEmb (Nat.min_le_left m n))
  let σn : Equiv.Perm (Fin n) :=
    τ.viaFintypeEmbedding (Fin.castLEEmb (Nat.min_le_right m n))
  have hsort :
      permutationOrthogonalMatrix τ.symm • (fun i ↦ |x i|) = xdesc := by
    -- The concrete sorting permutation sends `|x|` to its decreasing rearrangement `|x|↓`.
    have hsort_tuple :
        permutationOrthogonalMatrix τ.symm • (fun i ↦ |x i|) =
          _root_.descendingRearrangement (fun i ↦ |x i|) := by
      simpa [τ] using
        (descendingRearrangement_eq_sort_perm_smul (fun i ↦ |x i|))
    dsimp [xdesc]
    rw [Function.descendingRearrangement_eq_tupleSort]
    exact hsort_tuple
  have hτmul :
      permutationOrthogonalMatrix τ * permutationOrthogonalMatrix τ.symm =
        (1 : Matrix.orthogonalGroup (Fin (min m n)) ℝ) := by
    -- The inverse permutation cancels the sorting permutation inside the orthogonal group.
    apply Subtype.ext
    change τ.permMatrix ℝ * (τ⁻¹).permMatrix ℝ = 1
    calc
      τ.permMatrix ℝ * (τ⁻¹).permMatrix ℝ =
          (τ⁻¹ * τ).permMatrix ℝ :=
        (Matrix.permMatrix_mul (R := ℝ) (σ := τ⁻¹) (τ := τ)).symm
      _ = 1 := by simp
  have hunsort_smul :
      permutationOrthogonalMatrix τ • xdesc = (fun i ↦ |x i|) := by
    have happly :=
      congrArg
        (fun v : Fin (min m n) → ℝ ↦ permutationOrthogonalMatrix τ • v)
        hsort
    -- Applying the inverse sorting permutation recovers the original absolute values.
    calc
      permutationOrthogonalMatrix τ • xdesc =
          (permutationOrthogonalMatrix τ * permutationOrthogonalMatrix τ.symm) •
            (fun i ↦ |x i|) := by
              symm
              simpa [smul_smul] using happly
      _ = (1 : Matrix.orthogonalGroup (Fin (min m n)) ℝ) • (fun i ↦ |x i|) := by
            rw [hτmul]
      _ = (fun i ↦ |x i|) := by
            simp
  have hunsort :
      xdesc ∘ τ = (fun i ↦ |x i|) := by
    -- Rewriting the orthogonal action as coordinate permutation gives the desired vector identity.
    simpa [permutationOrthogonalMatrix_smul] using hunsort_smul
  have hperm :
      orthogonalRectangularDiagonal
          (permutationOrthogonalMatrix σm) (permutationOrthogonalMatrix σn) xdesc =
        rectangularDiagonal (fun i ↦ |x i|) := by
    -- The common permutation on rows and columns turns the sorted profile into the raw absolute
    -- diagonal profile.
    simpa [σm, σn, hunsort] using
      (rectangularDiagonal_perm_extension_eq (m := m) (n := n) τ xdesc)
  let U : Matrix.orthogonalGroup (Fin m) ℝ :=
    rectangularSignOrthogonal (m := m) (n := n) x * permutationOrthogonalMatrix σm
  let V : Matrix.orthogonalGroup (Fin n) ℝ := permutationOrthogonalMatrix σn
  refine ⟨U, V, ?_⟩
  -- Unsort `|x|↓` to the absolute diagonal profile, then restore the
  -- original signs by the row-sign orthogonal.
  calc
    rectangularDiagonal x =
        orthogonalRectangularDiagonal
          (rectangularSignOrthogonal (m := m) (n := n) x) 1
          (fun i ↦ |x i|) := by
            symm
            exact rectangularDiagonal_left_sign_eq (m := m) (n := n) x
    _ = orthogonalRectangularDiagonal U V xdesc := by
          dsimp [U, V]
          rw [orthogonalRectangularDiagonal_apply,
            orthogonalRectangularDiagonal_apply]
          rw [orthogonalRectangularDiagonal_apply] at hperm
          calc
            ((rectangularSignOrthogonal (m := m) (n := n) x :
                Matrix.orthogonalGroup (Fin m) ℝ) :
                Matrix (Fin m) (Fin m) ℝ) * rectangularDiagonal (fun i ↦ |x i|) *
                (((1 : Matrix.orthogonalGroup (Fin n) ℝ) :
                  Matrix (Fin n) (Fin n) ℝ)ᵀ) =
              ((rectangularSignOrthogonal (m := m) (n := n) x :
                  Matrix.orthogonalGroup (Fin m) ℝ) :
                  Matrix (Fin m) (Fin m) ℝ) *
                ((((permutationOrthogonalMatrix σm :
                    Matrix.orthogonalGroup (Fin m) ℝ) :
                    Matrix (Fin m) (Fin m) ℝ) * rectangularDiagonal xdesc) *
                  (((permutationOrthogonalMatrix σn :
                      Matrix.orthogonalGroup (Fin n) ℝ) :
                      Matrix (Fin n) (Fin n) ℝ)ᵀ)) := by
                rw [hperm]
                simp [Matrix.mul_assoc]
            _ =
              ((rectangularSignOrthogonal (m := m) (n := n) x *
                  permutationOrthogonalMatrix σm :
                    Matrix.orthogonalGroup (Fin m) ℝ) :
                    Matrix (Fin m) (Fin m) ℝ) * rectangularDiagonal xdesc *
                  (((permutationOrthogonalMatrix σn :
                      Matrix.orthogonalGroup (Fin n) ℝ) :
                      Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
                simp [Matrix.mul_assoc]

/-- The singular values of a real rectangular diagonal are the decreasing rearrangement of
the absolute values of its diagonal profile. -/
theorem singularValues_rectangularDiagonal_abs
    (x : Fin (min m n) → ℝ) :
    singular_value_function (rectangularDiagonal (m := m) (n := n) x) =
      Function.descendingRearrangement (fun i ↦ |x i|) := by
  obtain ⟨U, V, hUV⟩ := rectangularDiagonal_eq_orthogonalMap_abs_descending (m := m) (n := n) x
  rw [hUV]
  exact singularValues_orthogonalRectangularDiagonal
    U V (Function.descendingRearrangement (fun i ↦ |x i|))
    (Function.descendingRearrangement_nonneg _ (fun i ↦ abs_nonneg (x i)))
    (Function.descendingRearrangement_antitone _)

/-- Every real profile `x : Fin (min m n) → ℝ` gives an ordered singular-value vector of a
real `m × n` matrix by taking the decreasing rearrangement of its absolute coordinates. -/
theorem exists_matrix_singular_value_eq_abs_descendingRearrangement
    (x : Fin (min m n) → ℝ) :
    ∃ X : Matrix (Fin m) (Fin n) ℝ,
      singular_value_function X = Function.descendingRearrangement (fun i ↦ |x i|) :=
  ⟨rectangularDiagonal x, singularValues_rectangularDiagonal_abs x⟩

/-- Changing the row and column bases of a rectangular diagonal realization composes
its factors with the inverses of the respective basis changes. -/
theorem orthogonalRectangularDiagonal_transport
    (U U₁ : orthogonalGroup (Fin m) ℝ) (V V₁ : orthogonalGroup (Fin n) ℝ)
    (x : Fin (min m n) → ℝ) :
    (U : Matrix (Fin m) (Fin m) ℝ)ᵀ * orthogonalRectangularDiagonal U₁ V₁ x *
        (V : Matrix (Fin n) (Fin n) ℝ) =
      orthogonalRectangularDiagonal (U⁻¹ * U₁) (V⁻¹ * V₁) x := by
  simp [orthogonalRectangularDiagonal_apply, Matrix.transpose_mul, Matrix.mul_assoc,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Transporting a rectangular diagonal realization back through its own bases recovers
the rectangular diagonal. -/
theorem orthogonalRectangularDiagonal_cancel
    (U : orthogonalGroup (Fin m) ℝ) (V : orthogonalGroup (Fin n) ℝ)
    (x : Fin (min m n) → ℝ) :
    (U : Matrix (Fin m) (Fin m) ℝ)ᵀ * orthogonalRectangularDiagonal U V x *
        (V : Matrix (Fin n) (Fin n) ℝ) =
      rectangularDiagonal x := by
  simpa [orthogonalRectangularDiagonal_apply] using
    orthogonalRectangularDiagonal_transport U U V V x

/-- Orthogonal changes of row and column bases preserve the ordered singular values of a
real rectangular matrix. -/
theorem singularValues_orthogonal_transport
    (U : orthogonalGroup (Fin m) ℝ) (V : orthogonalGroup (Fin n) ℝ)
    (Z : Matrix (Fin m) (Fin n) ℝ) :
    singular_value_function ((U : Matrix (Fin m) (Fin m) ℝ)ᵀ * Z *
        (V : Matrix (Fin n) (Fin n) ℝ)) = singular_value_function Z := by
  obtain ⟨U₁, V₁, hZ⟩ := exists_orthogonal_svd Z
  rw [show (U : Matrix (Fin m) (Fin m) ℝ)ᵀ * Z * (V : Matrix (Fin n) (Fin n) ℝ) =
      orthogonalRectangularDiagonal (U⁻¹ * U₁) (V⁻¹ * V₁) (singular_value_function Z) by
    exact (congrArg (fun A ↦ (U : Matrix (Fin m) (Fin m) ℝ)ᵀ * A *
      (V : Matrix (Fin n) (Fin n) ℝ)) hZ).trans
        (orthogonalRectangularDiagonal_transport U U₁ V V₁ (singular_value_function Z))]
  exact singularValues_orthogonalRectangularDiagonal _ _ _
    (singular_value_function_nonneg Z) (singular_value_function_antitone Z)

/-- The ordered singular values of an orthogonal rectangular diagonal realization are the
decreasing rearrangement of the absolute values of its real profile. -/
theorem singularValues_orthogonalDiagonal_eq_abs_descending
    (U : orthogonalGroup (Fin m) ℝ) (V : orthogonalGroup (Fin n) ℝ)
    (z : Fin (min m n) → ℝ) :
    singular_value_function (orthogonalRectangularDiagonal U V z) =
      Function.descendingRearrangement (fun i ↦ |z i|) := by
  have h := singularValues_orthogonal_transport U V (orthogonalRectangularDiagonal U V z)
  rw [orthogonalRectangularDiagonal_cancel] at h
  exact h.symm.trans (singularValues_rectangularDiagonal_abs z)

end Matrix

section

variable {m n : ℕ}

/-- The row sign is `-1` at common diagonal coordinate `i` and `1` elsewhere. -/
def row_coordinate_sign_pattern (i : Fin (min m n)) : Fin m → ℝ :=
  fun j ↦ if j.1 = i.1 then -1 else 1

/-- The column sign is `-1` at common diagonal coordinate `i` and `1` elsewhere. -/
def column_coordinate_sign_pattern (i : Fin (min m n)) : Fin n → ℝ :=
  fun j ↦ if j.1 = i.1 then -1 else 1

/-- The diagonal matrix of the row signs at coordinate `i` is orthogonal. -/
lemma rowCoordinateSignFlip_mem_orthogonalGroup
    (i : Fin (min m n)) :
    Matrix.diagonal (row_coordinate_sign_pattern (m := m) (n := n) i) ∈
      Matrix.orthogonalGroup (Fin m) ℝ := by
  let s : Fin m → ℝ := row_coordinate_sign_pattern (m := m) (n := n) i
  have hsq : ∀ j : Fin m, s j * s j = 1 := by
    -- Every row sign is either `-1` or `1`, so its square is `1`.
    intro j
    by_cases hj : j.1 = i.1
    · simp [s, row_coordinate_sign_pattern, hj]
    · simp [s, row_coordinate_sign_pattern, hj]
  simpa only [Matrix.diagonalOrthogonalOfSqEqOne_coe] using
    (Matrix.diagonalOrthogonalOfSqEqOne s hsq).property

/-- The orthogonal diagonal matrix that flips row coordinate `i`. -/
def rowCoordinateSignFlip
    (i : Fin (min m n)) : Matrix.orthogonalGroup (Fin m) ℝ :=
  ⟨Matrix.diagonal (row_coordinate_sign_pattern (m := m) (n := n) i),
    rowCoordinateSignFlip_mem_orthogonalGroup (m := m) (n := n) i⟩

/-- The diagonal matrix of the column signs at coordinate `i` is orthogonal. -/
lemma columnCoordinateSignFlip_mem_orthogonalGroup
    (i : Fin (min m n)) :
    Matrix.diagonal (column_coordinate_sign_pattern (m := m) (n := n) i) ∈
      Matrix.orthogonalGroup (Fin n) ℝ := by
  let s : Fin n → ℝ := column_coordinate_sign_pattern (m := m) (n := n) i
  have hsq : ∀ j : Fin n, s j * s j = 1 := by
    -- Every column sign is either `-1` or `1`, so its square is `1`.
    intro j
    by_cases hj : j.1 = i.1
    · simp [s, column_coordinate_sign_pattern, hj]
    · simp [s, column_coordinate_sign_pattern, hj]
  simpa only [Matrix.diagonalOrthogonalOfSqEqOne_coe] using
    (Matrix.diagonalOrthogonalOfSqEqOne s hsq).property

/-- The orthogonal diagonal matrix that flips column coordinate `i`. -/
def columnCoordinateSignFlip
    (i : Fin (min m n)) : Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨Matrix.diagonal (column_coordinate_sign_pattern (m := m) (n := n) i),
    columnCoordinateSignFlip_mem_orthogonalGroup (m := m) (n := n) i⟩

/-- Paired row/column coordinate sign flips act entrywise by multiplying
the corresponding row and column signs. -/
lemma pairedCoordinateSignFlip_conjugate_apply
    (i : Fin (min m n)) (W : Matrix (Fin m) (Fin n) ℝ) (j : Fin m) (k : Fin n) :
    (((rowCoordinateSignFlip (m := m) (n := n) i : Matrix (Fin m) (Fin m) ℝ) * W *
      ((columnCoordinateSignFlip (m := m) (n := n) i : Matrix (Fin n) (Fin n) ℝ)ᵀ)) j k) =
      row_coordinate_sign_pattern (m := m) (n := n) i j * W j k *
        column_coordinate_sign_pattern (m := m) (n := n) i k := by
  -- Both sign-flip matrices are diagonal, so left multiplication rescales rows and right
  -- multiplication rescales columns.
  calc
    (((rowCoordinateSignFlip (m := m) (n := n) i : Matrix (Fin m) (Fin m) ℝ) * W *
        ((columnCoordinateSignFlip (m := m) (n := n) i : Matrix (Fin n) (Fin n) ℝ)ᵀ)) j k)
      = (((Matrix.diagonal (row_coordinate_sign_pattern (m := m) (n := n) i)) * W) *
          Matrix.diagonal (column_coordinate_sign_pattern (m := m) (n := n) i)) j k := by
            simp [rowCoordinateSignFlip, columnCoordinateSignFlip]
    _ = (((Matrix.diagonal (row_coordinate_sign_pattern (m := m) (n := n) i)) * W) j k) *
          column_coordinate_sign_pattern (m := m) (n := n) i k := by
            rw [Matrix.mul_diagonal]
    _ = row_coordinate_sign_pattern (m := m) (n := n) i j * W j k *
          column_coordinate_sign_pattern (m := m) (n := n) i k := by
            rw [Matrix.diagonal_mul]

/-- The paired coordinate sign flips fix every rectangular diagonal
matrix. -/
lemma pairedCoordinateSignFlip_fixes_rectangularDiagonal
    (i : Fin (min m n)) (d : Fin (min m n) → ℝ) :
    Matrix.orthogonalRectangularDiagonal
        (rowCoordinateSignFlip (m := m) (n := n) i)
        (columnCoordinateSignFlip (m := m) (n := n) i) d =
      Matrix.rectangularDiagonal d := by
  ext j k
  by_cases hjk : j.1 = k.1
  · -- On the common diagonal, the paired row and column signs cancel.
    rw [Matrix.orthogonalRectangularDiagonal_apply, pairedCoordinateSignFlip_conjugate_apply]
    by_cases hji : j.1 = i.1
    · have hki : k.1 = i.1 := by
          simpa [hjk] using hji
      simp [Matrix.rectangularDiagonal_apply, row_coordinate_sign_pattern,
        column_coordinate_sign_pattern, hjk, hki]
    · have hki : ¬ k.1 = i.1 := by
          simpa [hjk] using hji
      simp [Matrix.rectangularDiagonal_apply, row_coordinate_sign_pattern,
        column_coordinate_sign_pattern, hjk, hki]
  · -- Away from the common diagonal, the rectangular diagonal profile is already zero.
    rw [Matrix.orthogonalRectangularDiagonal_apply, pairedCoordinateSignFlip_conjugate_apply]
    simp [Matrix.rectangularDiagonal_apply, row_coordinate_sign_pattern,
      column_coordinate_sign_pattern, hjk]

/-- If a rectangular matrix is fixed by every paired row/column coordinate
sign flip, then it is rectangular diagonal. -/
lemma eq_rectangularDiagonal_of_fixed_by_pairedCoordinateSignFlip
    (W : Matrix (Fin m) (Fin n) ℝ)
    (hfix : ∀ i : Fin (min m n),
      ((rowCoordinateSignFlip (m := m) (n := n) i : Matrix (Fin m) (Fin m) ℝ) * W *
        ((columnCoordinateSignFlip (m := m) (n := n) i : Matrix (Fin n) (Fin n) ℝ)ᵀ)) = W) :
    ∃ w : Fin (min m n) → ℝ, W = Matrix.rectangularDiagonal w := by
  let w : Fin (min m n) → ℝ :=
    fun i ↦
      W ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.min_le_left m n)⟩
        ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.min_le_right m n)⟩
  refine ⟨w, ?_⟩
  ext j k
  by_cases hjk : j.1 = k.1
  · let i : Fin (min m n) := ⟨j.1, Nat.lt_min.mpr ⟨j.2, hjk ▸ k.2⟩⟩
    have hj :
        (⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.min_le_left m n)⟩ : Fin m) = j := by
      ext
      rfl
    have hk :
        (⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.min_le_right m n)⟩ : Fin n) = k := by
      ext
      exact hjk
    -- On the common diagonal, the surviving entry is exactly the corresponding profile entry of `w`.
    calc
      W j k
          = W ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.min_le_left m n)⟩ k := by
              have hleft :
                  W j k = W ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.min_le_left m n)⟩ k := by
                simpa using congrArg (fun jj : Fin m ↦ W jj k) hj.symm
              exact hleft
      _ = W ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.min_le_left m n)⟩
            ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.min_le_right m n)⟩ := by
              have hright :
                  W ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.min_le_left m n)⟩ k =
                    W ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.min_le_left m n)⟩
                      ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.min_le_right m n)⟩ := by
                simpa using
                  congrArg
                    (fun kk : Fin n ↦
                      W ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.min_le_left m n)⟩ kk)
                    hk.symm
              exact hright
      _ = Matrix.rectangularDiagonal w j k := by
            simp [w, Matrix.rectangularDiagonal_apply, hjk, i]
  · have hchoice : j.1 < min m n ∨ k.1 < min m n := by
      by_cases hmn : m ≤ n
      · rw [Nat.min_eq_left hmn]
        exact Or.inl j.2
      · have hnm : n ≤ m := Nat.le_of_not_ge hmn
        rw [Nat.min_eq_right hnm]
        exact Or.inr k.2
    have hzero : W j k = 0 := by
      rcases hchoice with hjlt | hklt
      · let i : Fin (min m n) := ⟨j.1, hjlt⟩
        have hentry := congrArg (fun A : Matrix (Fin m) (Fin n) ℝ ↦ A j k) (hfix i)
        have hk_ne : ¬ k.1 = j.1 := by
          simpa [eq_comm] using hjk
        have hneg : -W j k = W j k := by
          simpa [i, pairedCoordinateSignFlip_conjugate_apply, row_coordinate_sign_pattern,
            column_coordinate_sign_pattern, hk_ne] using hentry
        linarith
      · let i : Fin (min m n) := ⟨k.1, hklt⟩
        have hentry := congrArg (fun A : Matrix (Fin m) (Fin n) ℝ ↦ A j k) (hfix i)
        have hj_ne : ¬ j.1 = k.1 := hjk
        have hneg : -W j k = W j k := by
          simpa [i, pairedCoordinateSignFlip_conjugate_apply, row_coordinate_sign_pattern,
            column_coordinate_sign_pattern, hj_ne] using hentry
        linarith
    -- Away from the common diagonal, the fixed-point condition forces the entry to vanish.
    simp [Matrix.rectangularDiagonal_apply, hjk, hzero]

end
