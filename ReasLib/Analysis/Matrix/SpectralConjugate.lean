/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module
public import Mathlib.Tactic
public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Analysis.Convex.Birkhoff
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Order.Monotone.Monovary
public import ReasLib.Analysis.Convex.Conjugate
public import ReasLib.Analysis.FunctionSymmetry.PermutationSymmetry
public import ReasLib.Analysis.Matrix.Spectrum
public import ReasLib.Analysis.Matrix.Symmetric
public import ReasLib.LinearAlgebra.Matrix.OrthogonalGroup
public import ReasLib.Analysis.Matrix.DoublyStochastic
public import ReasLib.LinearAlgebra.Matrix.Permutation
public import ReasLib.Analysis.Matrix.Fan

/-!
# Fenchel conjugates of eigenvalue functions

The Fenchel conjugate of a permutation-symmetric profile lifted to real symmetric
matrices is the conjugate of the profile evaluated on the ordered eigenvalues. The
matrix pairing is the Frobenius inner product, expressed as the trace of a product.
Fan's trace inequality bounds that pairing by the dot product of the ordered
eigenvalues, and matrices diagonal in a common orthogonal basis realize the vector
pairing used for the reverse bound.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 7.
-/

@[expose] public section

open Matrix
open InnerProductSpace
open scoped BigOperators Matrix.Norms.Frobenius

noncomputable section

section

variable {n : ℕ}

-- Local declaration justification (source-local notation): preserve the source matrix notation across the migrated proof.
local notation "Mₙ" => Matrix (Fin n) (Fin n) ℝ
-- Local declaration justification (source-local notation): preserve the source symmetric-matrix notation across the migrated proof.
local notation "𝕊" => symmetricMatrices n

/-- The Frobenius inner product of real matrices is the entrywise double sum. -/
lemma matrix_inner_eq_sum_mul (A B : Mₙ) :
    ⟪A, B⟫_ℝ = ∑ i, ∑ j, A i j * B i j := by
  -- Rewrite the Frobenius inner product through the nested `ℓ²` model of matrices.
  change inner ℝ (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ A i j)
      (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ B i j) =
    ∑ i, ∑ j, A i j * B i j
  rw [PiLp.inner_apply]
  have hrow :
      ∀ i,
        ⟪WithLp.toLp 2 (fun j ↦ A i j), WithLp.toLp 2 (fun j ↦ B i j)⟫_ℝ =
          ∑ j, A i j * B i j := by
    intro i
    -- On each row, the Euclidean inner product is the coordinate dot product.
    simpa [dotProduct, mul_comm] using
      EuclideanSpace.inner_toLp_toLp (fun j ↦ A i j) (fun j ↦ B i j)
  simp [hrow]

/-- The Riesz pairing on real symmetric matrices is the trace pairing `Tr(XY)`. -/
lemma toDualMap_apply_eq_trace_mul (X Y : 𝕊) :
    (toDualMap ℝ 𝕊 Y : Module.Dual ℝ 𝕊) X = Matrix.trace ((X : Mₙ) * (Y : Mₙ)) := by
  -- Move from the submodule Riesz map to the ambient Frobenius inner product.
  change ⟪Y, X⟫_ℝ = Matrix.trace ((X : Mₙ) * (Y : Mₙ))
  rw [Submodule.coe_inner]
  calc
    ⟪(Y : Mₙ), (X : Mₙ)⟫_ℝ = ∑ i, ∑ j, (Y : Mₙ) i j * (X : Mₙ) i j := by
      rw [matrix_inner_eq_sum_mul]
    _ = Matrix.trace ((Y : Mₙ) * (X : Mₙ)) := by
      symm
      exact matrixDotProduct_eq_sum_mul_symmetricMatrices Y X
    _ = Matrix.trace ((X : Mₙ) * (Y : Mₙ)) := by
      -- For real symmetric matrices, transposing swaps the factors without changing the trace.
      rw [← Matrix.trace_transpose (A := (Y : Mₙ) * (X : Mₙ)), Matrix.transpose_mul]
      simp

/-- An antitone finite vector equals its decreasing rearrangement. -/
lemma descendingRearrangement_eq_self_of_antitone (x : Fin n → ℝ) (hx : Antitone x) :
    descendingRearrangement x = x := by
  have hsorted : x ∘ Fin.revPerm = x ∘ Tuple.sort x := by
    -- `x ∘ Fin.revPerm` is monotone because `x` is antitone.
    rw [Tuple.comp_sort_eq_comp_iff_monotone]
    intro i j hij
    exact hx (by simpa using hij)
  ext i
  -- Evaluate the sorted identity at the reversed index and simplify.
  have hi := congrFun hsorted (Fin.revPerm i)
  simpa [descendingRearrangement, Function.comp_def] using hi.symm

/-- Against an antitone target vector, decreasing rearrangement does not decrease the dot product. -/
lemma dotProduct_le_dotProduct_descendingRearrangement
    (x y : Fin n → ℝ) (hy : Antitone y) :
    dotProduct x y ≤ dotProduct (descendingRearrangement x) y := by
  let σ : Equiv.Perm (Fin n) := Fin.revPerm.symm * (Tuple.sort x).symm
  have hx : ∀ i, x i = descendingRearrangement x (σ i) := by
    intro i
    -- The chosen permutation unsorts `descendingRearrangement x` back to `x`.
    simp [σ, descendingRearrangement, Function.comp_def, Equiv.Perm.coe_mul]
  have hmono : Monovary y (descendingRearrangement x) := hy.monovary (descendingRearrangement_antitone x)
  have hσ := Monovary.sum_mul_comp_perm_le_sum_mul (σ := σ) hmono
  rw [dotProduct, dotProduct]
  convert! hσ using 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [hx i, mul_comm]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [mul_comm]

/-- A real diagonal matrix is symmetric. -/
lemma diagonal_mem_symmetricMatrices (x : Fin n → ℝ) :
    Matrix.diagonal x ∈ 𝕊 := by
  -- Diagonal matrices are fixed by transpose.
  rw [mem_symmetricMatrices_iff]
  simp

/-- An orthogonal conjugate of a real diagonal matrix is symmetric. -/
lemma orthogonal_conjugate_diagonal_mem
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (x : Fin n → ℝ) :
    (U : Mₙ) * Matrix.diagonal x * (U : Mₙ)ᵀ ∈ 𝕊 := by
  -- Transpose the product and simplify the diagonal transpose.
  rw [mem_symmetricMatrices_iff]
  simp [Matrix.transpose_mul, mul_assoc]

/-- The zero-indexed Hermitian eigenvalue list of an antitone diagonal matrix is its diagonal. -/
lemma diagonal_eigenvalues_zero_indexed_of_antitone
    (x : Fin n → ℝ) (hx : Antitone x) :
    let A : Mₙ := Matrix.diagonal x
    let hA : A.IsHermitian := by simp [A]
    hA.eigenvalues₀ = fun j : Fin (Fintype.card (Fin n)) ↦ x (Fin.cast (by simp) j) := by
  let A : Mₙ := Matrix.diagonal x
  let hA : A.IsHermitian := by simp [A]
  have hcast_anti :
      Antitone (fun j : Fin (Fintype.card (Fin n)) ↦ x (Fin.cast (by simp) j)) := by
    -- Transport the monotonicity across the canonical `Fin.cast`.
    intro a b hab
    exact hx (by simpa using hab)
  have hroots :
      A.charpoly.roots =
        Multiset.map
          (RCLike.ofReal ∘ fun j : Fin (Fintype.card (Fin n)) ↦ x (Fin.cast (by simp) j))
          Finset.univ.val := by
    -- The roots of a diagonal characteristic polynomial are the diagonal entries.
    rw [show A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (x i)) by
      simpa [A] using Matrix.charpoly_diagonal x]
    rw [Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hsort :
      (A.charpoly.roots.map RCLike.re).sort (· ≥ ·) =
        List.ofFn (fun j : Fin (Fintype.card (Fin n)) ↦ x (Fin.cast (by simp) j)) := by
    -- Both sides are the decreasing sort of the same real-root multiset.
    simp_rw [hroots, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn,
      Function.comp_def, RCLike.ofReal_re, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hcast_anti.sortedGE_ofFn
  exact List.ofFn_inj.1 (hA.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)

/-- The ordered eigenvalue map of a diagonal symmetric matrix is its decreasing diagonal. -/
lemma diagonal_symmetric_eigenvalue_function_eq_of_antitone
    (x : Fin n → ℝ) (hx : Antitone x) :
    symmetric_eigenvalue_function ⟨Matrix.diagonal x, diagonal_mem_symmetricMatrices x⟩ = x := by
  ext i
  rw [symmetric_eigenvalue_function_apply]
  have hdiag := diagonal_eigenvalues_zero_indexed_of_antitone (n := n) x hx
  simpa using congrFun hdiag (Fin.cast (Fintype.card_fin n).symm i)

/-- Orthogonal conjugation of a decreasing diagonal preserves its ordered eigenvalue vector. -/
lemma orthogonal_diagonal_symmetric_eigenvalue_function_eq_of_antitone
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (x : Fin n → ℝ) (hx : Antitone x) :
    symmetric_eigenvalue_function
        ⟨(U : Mₙ) * Matrix.diagonal x * (U : Mₙ)ᵀ,
          orthogonal_conjugate_diagonal_mem U x⟩ = x := by
  let Z : 𝕊 :=
    ⟨(U : Mₙ) * Matrix.diagonal x * (U : Mₙ)ᵀ, orthogonal_conjugate_diagonal_mem U x⟩
  let D : 𝕊 := ⟨Matrix.diagonal x, diagonal_mem_symmetricMatrices x⟩
  have hchar : ((Z : Mₙ)).charpoly = ((D : Mₙ)).charpoly := by
    simpa [Z, D] using
      (orthogonal_conjugate_diagonal_charpoly_eq x (U : Mₙ)ᵀ
        ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 U.2))
  have heig0 : Z.property.isHermitian.eigenvalues₀ = D.property.isHermitian.eigenvalues₀ := by
    -- The ordered zero-indexed Hermitian spectrum is determined by the characteristic polynomial.
    simp_rw [← List.ofFn_inj, ← Z.property.isHermitian.sort_roots_charpoly_eq_eigenvalues₀,
      ← D.property.isHermitian.sort_roots_charpoly_eq_eigenvalues₀, hchar]
  ext i
  rw [symmetric_eigenvalue_function_apply]
  have hdiag := diagonal_eigenvalues_zero_indexed_of_antitone (n := n) x hx
  simpa [D] using congrFun (heig0.trans hdiag) (Fin.cast (Fintype.card_fin n).symm i)

/-- Every real symmetric matrix has an orthogonal diagonalization with the Hermitian eigenvalues on the diagonal. -/
lemma exists_orthogonal_diagonalization_with_eigenvalues (Y : 𝕊) :
    ∃ U : Matrix.orthogonalGroup (Fin n) ℝ,
      (Y : Mₙ) = (U : Mₙ) * Matrix.diagonal Y.property.isHermitian.eigenvalues * (U : Mₙ)ᵀ := by
  let hY : (Y : Mₙ).IsHermitian := Y.property.isHermitian
  refine ⟨hY.eigenvectorUnitary, ?_⟩
  -- Rewrite the Hermitian spectral theorem over `ℝ` into the orthogonal form.
  simpa [hY, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial,
    Function.comp_apply, mul_assoc] using! hY.spectral_theorem

/-- The Hermitian eigenvalue coordinates and `symmetric_eigenvalue_function` differ by a fixed permutation of `Fin n`. -/
lemma exists_eigenvalue_reindex_perm :
    ∃ σ : Equiv.Perm (Fin n), ∀ X : 𝕊,
      X.property.isHermitian.eigenvalues = symmetric_eigenvalue_function X ∘ σ := by
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  let c : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    { toFun := Fin.cast (Fintype.card_fin n).symm
      invFun := Fin.cast (Fintype.card_fin n)
      left_inv := by
        intro i
        simp
      right_inv := by
        intro i
        simp }
  refine ⟨e.trans c.symm, ?_⟩
  intro X
  -- Rewrite both eigenvalue enumerations to the common zero-indexed spectrum.
  ext i
  simp [Matrix.IsHermitian.eigenvalues, symmetric_eigenvalue_function, e, c, Function.comp_def]

/-- Reindexing both arguments of the finite Euclidean pairing by the same permutation leaves the dot product unchanged. -/
lemma dotProduct_comp_perm (σ : Equiv.Perm (Fin n)) (x y : Fin n → ℝ) :
    dotProduct (x ∘ σ) (y ∘ σ) = dotProduct x y := by
  -- Sum over the permuted index set and then collapse back to `Finset.univ`.
  simpa [dotProduct, Function.comp_def] using
    (σ.sum_comp Finset.univ (fun i : Fin n ↦ x i * y i) (by simp))

/-- Fan's trace inequality in ordered symmetric-eigenvalue coordinates. -/
lemma fan_inequality_trace_le_dotProduct_symmetric_eigenvalue_function
    (X Y : 𝕊) :
    Matrix.trace ((X : Mₙ) * (Y : Mₙ)) ≤
      dotProduct (symmetric_eigenvalue_function X) (symmetric_eigenvalue_function Y) := by
  obtain ⟨σ, hσ⟩ := exists_eigenvalue_reindex_perm (n := n)
  let hX : (X : Mₙ).IsHermitian := X.property.isHermitian
  let hY : (Y : Mₙ).IsHermitian := Y.property.isHermitian
  let U : Matrix.orthogonalGroup (Fin n) ℝ := hX.eigenvectorUnitary
  let W : Matrix.orthogonalGroup (Fin n) ℝ := hY.eigenvectorUnitary
  let Q : Matrix.orthogonalGroup (Fin n) ℝ := star U * W
  have hQ : ((Q : Mₙ)) = (U : Mₙ)ᵀ * (W : Mₙ) := by
    change star (U : Mₙ) * (W : Mₙ) = _
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hdiagX : (X : Mₙ) = (U : Mₙ) * Matrix.diagonal hX.eigenvalues * (U : Mₙ)ᵀ := by
    -- Use the Hermitian spectral theorem in real coordinates.
    simpa [hX, U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial,
      Function.comp_apply, mul_assoc] using! hX.spectral_theorem
  have hdiagY : (Y : Mₙ) = (W : Mₙ) * Matrix.diagonal hY.eigenvalues * (W : Mₙ)ᵀ := by
    -- The same diagonalization applies to `Y`.
    simpa [hY, W, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial,
      Function.comp_apply, mul_assoc] using! hY.spectral_theorem
  have htrace : Matrix.trace ((X : Mₙ) * (Y : Mₙ)) =
      Matrix.trace (Matrix.diagonal hX.eigenvalues * (Q : Mₙ) *
        Matrix.diagonal hY.eigenvalues * ((Q : Mₙ)ᵀ)) := by
    -- Cycle the trace so that the relative orthogonal matrix `Q = Uᵀ W` appears explicitly.
    conv_lhs => rw [hdiagX, hdiagY]
    rw [show Matrix.trace ((U : Mₙ) * Matrix.diagonal hX.eigenvalues * (U : Mₙ)ᵀ *
        ((W : Mₙ) * Matrix.diagonal hY.eigenvalues * (W : Mₙ)ᵀ))
        = Matrix.trace (((U : Mₙ) * Matrix.diagonal hX.eigenvalues) * ((U : Mₙ)ᵀ * (W : Mₙ)) *
            (Matrix.diagonal hY.eigenvalues * (W : Mₙ)ᵀ)) by
          simp [mul_assoc]]
    rw [Matrix.trace_mul_cycle ((U : Mₙ) * Matrix.diagonal hX.eigenvalues) ((U : Mₙ)ᵀ * (W : Mₙ))
      (Matrix.diagonal hY.eigenvalues * (W : Mₙ)ᵀ)]
    rw [show Matrix.trace ((Matrix.diagonal hY.eigenvalues * (W : Mₙ)ᵀ) *
        ((U : Mₙ) * Matrix.diagonal hX.eigenvalues) * ((U : Mₙ)ᵀ * (W : Mₙ)))
        = Matrix.trace ((Matrix.diagonal hY.eigenvalues * ((W : Mₙ)ᵀ * (U : Mₙ))) *
            (Matrix.diagonal hX.eigenvalues * ((U : Mₙ)ᵀ * (W : Mₙ)))) by
          simp [mul_assoc]]
    rw [Matrix.trace_mul_comm]
    simp [hQ, mul_assoc]
  -- Fan's inequality follows from the doubly stochastic reduction, then we reindex to `λ`.
  calc
    Matrix.trace ((X : Mₙ) * (Y : Mₙ))
      = Matrix.trace (Matrix.diagonal hX.eigenvalues * (Q : Mₙ) *
          Matrix.diagonal hY.eigenvalues * ((Q : Mₙ)ᵀ)) := htrace
    _ = dotProduct hX.eigenvalues ((fun i j : Fin n ↦ (Q i j)^2 : Mₙ) *ᵥ hY.eigenvalues) := by
          exact orthogonal_trace_reduction hX.eigenvalues hY.eigenvalues Q
    _ ≤ dotProduct hX.eigenvalues hY.eigenvalues := by
          exact doubly_stochastic_dotProduct_le_of_monovary _ _ _
            (hermitian_eigenvalues_monovary hX hY)
            (orthogonal_entrywise_sq_mem_doubly_stochastic Q)
    _ = dotProduct (symmetric_eigenvalue_function X ∘ σ) (symmetric_eigenvalue_function Y ∘ σ) := by
      rw [hσ X, hσ Y]
    _ = dotProduct (symmetric_eigenvalue_function X) (symmetric_eigenvalue_function Y) := by
      exact dotProduct_comp_perm σ
        (symmetric_eigenvalue_function X) (symmetric_eigenvalue_function Y)

/-- Conjugating a diagonal matrix by the permutation matrix of `σ` reindexes its diagonal entries by `σ`. -/
lemma diagonal_comp_perm_eq_orthogonal_conjugate
    (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    Matrix.diagonal (x ∘ σ) =
      ((permutationOrthogonalMatrix σ : Matrix.orthogonalGroup (Fin n) ℝ) : Mₙ) *
        Matrix.diagonal x *
        (((permutationOrthogonalMatrix σ : Matrix.orthogonalGroup (Fin n) ℝ) : Mₙ)ᵀ) := by
  -- Compute with the underlying permutation matrix; only one summand survives in each entry.
  change Matrix.diagonal (x ∘ σ) = σ.permMatrix ℝ * Matrix.diagonal x * (σ.permMatrix ℝ)ᵀ
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.mul_apply, Matrix.diagonal]
    rw [Finset.sum_eq_single (σ i)]
    · simp
    · intro b hb hne
      by_cases hbi : (Equiv.symm σ) b = i
      · have : b = σ i := by simpa using congrArg σ hbi
        contradiction
      · simp [hbi]
    · intro hnot
      simp at hnot
  · simp [Matrix.mul_apply, Matrix.diagonal, hij]
    rw [Finset.sum_eq_single (σ i)]
    · simp [hij]
    · intro b hb hne
      by_cases hbj : (Equiv.symm σ) b = j
      · have hbσ : b = σ j := by simpa using congrArg σ hbj
        by_cases hbi : σ i = b
        · exfalso
          apply hij
          apply σ.injective
          simpa [hbσ] using hbi
        · simp [hbj, hbi]
      · simp [hbj]
    · intro hnot
      simp at hnot

/-- Every real symmetric matrix admits an orthogonal diagonalization with diagonal `symmetric_eigenvalue_function`. -/
lemma exists_orthogonal_diagonalization_with_symmetric_eigenvalue_function
    (Y : 𝕊) :
    ∃ U : Matrix.orthogonalGroup (Fin n) ℝ,
      (Y : Mₙ) = (U : Mₙ) * Matrix.diagonal (symmetric_eigenvalue_function Y) * (U : Mₙ)ᵀ := by
  obtain ⟨σ, hσ⟩ := exists_eigenvalue_reindex_perm (n := n)
  rcases exists_orthogonal_diagonalization_with_eigenvalues Y with ⟨V, hV⟩
  let P : Matrix.orthogonalGroup (Fin n) ℝ := permutationOrthogonalMatrix σ
  refine ⟨V * P, ?_⟩
  -- Route correction: the imported diagonalization uses `eigenvalues`; conjugating the diagonal
  -- by the fixed permutation matrix converts it to `symmetric_eigenvalue_function`.
  calc
    (Y : Mₙ) = (V : Mₙ) * Matrix.diagonal Y.property.isHermitian.eigenvalues * (V : Mₙ)ᵀ := hV
    _ = (V : Mₙ) *
        (((P : Matrix.orthogonalGroup (Fin n) ℝ) : Mₙ) *
          Matrix.diagonal (symmetric_eigenvalue_function Y) *
          ((P : Mₙ)ᵀ)) *
        (V : Mₙ)ᵀ := by
          rw [hσ Y, diagonal_comp_perm_eq_orthogonal_conjugate σ (symmetric_eigenvalue_function Y)]
    _ = ((V * P : Matrix.orthogonalGroup (Fin n) ℝ) : Mₙ) *
        Matrix.diagonal (symmetric_eigenvalue_function Y) *
        (((V * P : Matrix.orthogonalGroup (Fin n) ℝ) : Mₙ)ᵀ) := by
          simp [mul_assoc, Matrix.transpose_mul]

/-- After diagonalizing `Y` in the ordered eigenvalue basis, the trace pairing with an orthogonal conjugate of `diag x` is the Euclidean pairing with `x` and `symmetric_eigenvalue_function Y`. -/
lemma trace_diagonal_mul_eq_dotProduct
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (Y : 𝕊)
    (hY : (Y : Mₙ) = (U : Mₙ) * Matrix.diagonal (symmetric_eigenvalue_function Y) * (U : Mₙ)ᵀ)
    (x : Fin n → ℝ) :
    Matrix.trace (((U : Mₙ) * Matrix.diagonal x * (U : Mₙ)ᵀ) * (Y : Mₙ)) =
      dotProduct x (symmetric_eigenvalue_function Y) := by
  have hU : ((U : Mₙ)ᵀ * (U : Mₙ)) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (A := (U : Mₙ)) (R := ℝ)).1 U.2
  -- Use the diagonalization of `Y`, cycle the trace, and then evaluate the diagonal trace.
  rw [hY]
  have hmul :
      ((U : Mₙ) * Matrix.diagonal x * (U : Mₙ)ᵀ) *
          ((U : Mₙ) * Matrix.diagonal (symmetric_eigenvalue_function Y) * (U : Mₙ)ᵀ) =
        (U : Mₙ) *
          (Matrix.diagonal x * Matrix.diagonal (symmetric_eigenvalue_function Y)) *
          (U : Mₙ)ᵀ := by
    calc
      ((U : Mₙ) * Matrix.diagonal x * (U : Mₙ)ᵀ) *
          ((U : Mₙ) * Matrix.diagonal (symmetric_eigenvalue_function Y) * (U : Mₙ)ᵀ)
        = (U : Mₙ) * Matrix.diagonal x *
            (((U : Mₙ)ᵀ * (U : Mₙ)) * Matrix.diagonal (symmetric_eigenvalue_function Y)) *
            (U : Mₙ)ᵀ := by
              simp [mul_assoc]
      _ = (U : Mₙ) * Matrix.diagonal x * Matrix.diagonal (symmetric_eigenvalue_function Y) *
            (U : Mₙ)ᵀ := by
              rw [hU]
              simp
      _ = (U : Mₙ) *
            (Matrix.diagonal x * Matrix.diagonal (symmetric_eigenvalue_function Y)) *
            (U : Mₙ)ᵀ := by
              simp [mul_assoc]
  rw [hmul]
  rw [Matrix.trace_mul_cycle (U : Mₙ)
    (Matrix.diagonal x * Matrix.diagonal (symmetric_eigenvalue_function Y)) ((U : Mₙ)ᵀ)]
  rw [hU]
  simp [Matrix.trace_diagonal, dotProduct]

@[deprecated trace_diagonal_mul_eq_dotProduct (since := "2026-10-18")]
alias trace_orthogonal_diagonal_mul_eq_dotProduct_symmetric_eigenvalue_function := trace_diagonal_mul_eq_dotProduct

-- Proof sketch: prove the two inequalities from the textbook. For the `≤` direction, expand the
-- left-hand conjugate on `𝕊` using the Frobenius/trace pairing identified by `toDualMap`, apply
-- Fan's inequality to bound `Tr(XY)` by the Euclidean pairing of the ordered eigenvalue vectors,
-- and then recognize the resulting supremum as `f* (λ Y)`. For the reverse inequality, diagonalize
-- `Y`, restrict the left-hand supremum to matrices sharing this eigenbasis, and rewrite those
-- matrices as conjugates of diagonal matrices so that the spectral term reduces to `f`.
/-- For a permutation-symmetric function `f` on `ℝ^n`, the Fenchel conjugate of the spectral
function `f ∘ symmetric_eigenvalue_function` on real symmetric matrices, viewed through the
Frobenius Riesz map, is the vector-side conjugate composed with the ordered eigenvalue map. -/
theorem spectral_conjugate_formula
    (f : (Fin n → ℝ) → EReal) (hf : IsPermutationSymmetricFunction f) :
    (fun Y : 𝕊 ↦ conjugate_function (f ∘ symmetric_eigenvalue_function) ↑(toDualMap ℝ 𝕊 Y)) =
      fun Y : 𝕊 ↦ conjugate_function f (dotProductEquiv ℝ (Fin n) (symmetric_eigenvalue_function Y)) :=
  by
    ext Y
    rw [conjugate_function_apply, conjugate_function_apply]
    have hf_desc :
        ∀ x : Fin n → ℝ, f x = f (descendingRearrangement x) :=
      ((isPermutationSymmetricFunction_iff_forall_eq_descendingRearrangement f).1 hf).2
    apply le_antisymm
    · refine sSup_le ?_
      rintro z ⟨X, rfl⟩
      -- Use the trace pairing formula and Fan's inequality, then insert `λ(X)` as a vector witness.
      calc
        (((toDualMap ℝ 𝕊 Y : Module.Dual ℝ 𝕊) X : ℝ) : EReal) - f (symmetric_eigenvalue_function X)
          = ((Matrix.trace ((X : Mₙ) * (Y : Mₙ)) : ℝ) : EReal) - f (symmetric_eigenvalue_function X) := by
              rw [toDualMap_apply_eq_trace_mul]
        _ ≤ ((dotProduct (symmetric_eigenvalue_function X) (symmetric_eigenvalue_function Y) : ℝ) : EReal) -
              f (symmetric_eigenvalue_function X) := by
              have hfan :
                  (((Matrix.trace ((X : Mₙ) * (Y : Mₙ)) : ℝ) : EReal)) ≤
                    (((dotProduct (symmetric_eigenvalue_function X)
                        (symmetric_eigenvalue_function Y) : ℝ) : EReal)) := by
                exact_mod_cast
                  fan_inequality_trace_le_dotProduct_symmetric_eigenvalue_function X Y
              simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
                add_le_add_left hfan (-f (symmetric_eigenvalue_function X))
        _ ≤ sSup (Set.range fun x : Fin n → ℝ ↦
              (((dotProductEquiv ℝ (Fin n) (symmetric_eigenvalue_function Y)) x : ℝ) : EReal) -
                f x) := by
              simpa [dotProductEquiv, dotProduct_comm] using
                (le_sSup (Set.mem_range_self (symmetric_eigenvalue_function X)) :
                  ((((dotProductEquiv ℝ (Fin n) (symmetric_eigenvalue_function Y))
                      (symmetric_eigenvalue_function X) : ℝ) : EReal) -
                      f (symmetric_eigenvalue_function X)) ≤
                    sSup (Set.range fun x : Fin n → ℝ ↦
                      (((dotProductEquiv ℝ (Fin n) (symmetric_eigenvalue_function Y)) x : ℝ) :
                        EReal) - f x))
    · refine sSup_le ?_
      rintro z ⟨x, rfl⟩
      obtain ⟨U, hY⟩ := exists_orthogonal_diagonalization_with_symmetric_eigenvalue_function Y
      let Z : 𝕊 :=
        ⟨(U : Mₙ) * Matrix.diagonal (descendingRearrangement x) * (U : Mₙ)ᵀ,
          orthogonal_conjugate_diagonal_mem U (descendingRearrangement x)⟩
      have hdot :
          dotProduct x (symmetric_eigenvalue_function Y) ≤
            dotProduct (descendingRearrangement x) (symmetric_eigenvalue_function Y) :=
        dotProduct_le_dotProduct_descendingRearrangement x
          (symmetric_eigenvalue_function Y) (symmetric_eigenvalue_function_antitone Y)
      have hsort :
          ((((dotProductEquiv ℝ (Fin n) (symmetric_eigenvalue_function Y)) x : ℝ) : EReal) - f x) ≤
            ((((dotProductEquiv ℝ (Fin n) (symmetric_eigenvalue_function Y)) (descendingRearrangement x) : ℝ) : EReal) -
              f (descendingRearrangement x)) := by
        -- Sorting increases the linear term against the decreasing eigenvalue vector, while `f`
        -- is unchanged by permutation symmetry.
        rw [hf_desc x]
        have hdotE :
            ((((dotProductEquiv ℝ (Fin n) (symmetric_eigenvalue_function Y)) x : ℝ) : EReal)) ≤
              ((((dotProductEquiv ℝ (Fin n) (symmetric_eigenvalue_function Y)) (descendingRearrangement x) : ℝ) : EReal)) := by
          simpa [dotProductEquiv, dotProduct_comm] using (show
            dotProduct x (symmetric_eigenvalue_function Y) ≤
              dotProduct (descendingRearrangement x) (symmetric_eigenvalue_function Y) from hdot)
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
          add_le_add_left hdotE (-f (descendingRearrangement x))
      have htrace :
          Matrix.trace (((U : Mₙ) * Matrix.diagonal (descendingRearrangement x) * (U : Mₙ)ᵀ) * (Y : Mₙ)) =
            dotProduct (descendingRearrangement x) (symmetric_eigenvalue_function Y) :=
        trace_diagonal_mul_eq_dotProduct U Y hY (descendingRearrangement x)
      have hspec :
          symmetric_eigenvalue_function Z = descendingRearrangement x :=
        orthogonal_diagonal_symmetric_eigenvalue_function_eq_of_antitone U (descendingRearrangement x)
          (descendingRearrangement_antitone x)
      have hpair :
          ((((dotProductEquiv ℝ (Fin n) (symmetric_eigenvalue_function Y)) (descendingRearrangement x) : ℝ) : EReal)) =
            (((toDualMap ℝ 𝕊 Y : Module.Dual ℝ 𝕊) Z : ℝ) : EReal) := by
        rw [toDualMap_apply_eq_trace_mul Z Y, htrace]
        simp [dotProductEquiv, dotProduct_comm]
      -- Realize the sorted vector witness by an orthogonal conjugate of a diagonal matrix.
      calc
        ((((dotProductEquiv ℝ (Fin n) (symmetric_eigenvalue_function Y)) x : ℝ) : EReal) - f x)
          ≤ ((((dotProductEquiv ℝ (Fin n) (symmetric_eigenvalue_function Y)) (descendingRearrangement x) : ℝ) : EReal) -
              f (descendingRearrangement x)) := hsort
        _ = (((toDualMap ℝ 𝕊 Y : Module.Dual ℝ 𝕊) Z : ℝ) : EReal) -
              f (symmetric_eigenvalue_function Z) := by
              rw [hpair, ← hspec]
        _ ≤ sSup (Set.range fun X : 𝕊 ↦
              (((toDualMap ℝ 𝕊 Y : Module.Dual ℝ 𝕊) X : ℝ) : EReal) -
                f (symmetric_eigenvalue_function X)) := by
              exact le_sSup (Set.mem_range_self Z)

end
