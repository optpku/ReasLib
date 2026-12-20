/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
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

/-- The ordered eigenvalue map of a diagonal symmetric matrix is its decreasing diagonal. -/
lemma diagonal_symmetric_eigenvalue_function_eq_of_antitone
    (x : Fin n → ℝ) (hx : Antitone x) :
    symmetricMatrices.orderedEigenvalues ⟨Matrix.diagonal x, diagonal_mem_symmetricMatrices x⟩ = x := by
  exact Matrix.orderedEigenvalues_diagonal_of_antitone hx

/-- Orthogonal conjugation of a decreasing diagonal preserves its ordered eigenvalue vector. -/
lemma orthogonal_diagonal_symmetric_eigenvalue_function_eq_of_antitone
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (x : Fin n → ℝ) (hx : Antitone x) :
    symmetricMatrices.orderedEigenvalues
        ⟨(U : Mₙ) * Matrix.diagonal x * (U : Mₙ)ᵀ,
          orthogonal_conjugate_diagonal_mem U x⟩ = x := by
  let Z : 𝕊 :=
    ⟨(U : Mₙ) * Matrix.diagonal x * (U : Mₙ)ᵀ, orthogonal_conjugate_diagonal_mem U x⟩
  let D : 𝕊 := ⟨Matrix.diagonal x, diagonal_mem_symmetricMatrices x⟩
  exact (symmetricMatrices.orderedEigenvalues_eq_of_charpoly_eq Z D
    (Matrix.charpoly_conj_of_mul_eq_one ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp U.2))).trans
      (diagonal_symmetric_eigenvalue_function_eq_of_antitone x hx)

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
      dotProduct (symmetricMatrices.orderedEigenvalues X) (symmetricMatrices.orderedEigenvalues Y) := by
  have h := fan_inequality_trace_le_dotProduct_eigenvalues X Y
  dsimp only at h
  rw [symmetricMatrices.eigenvalues_eq_ordered_comp_perm X,
    symmetricMatrices.eigenvalues_eq_ordered_comp_perm Y, dotProduct_comp_perm] at h
  exact h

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

/-- Every real symmetric matrix admits an orthogonal diagonalization with diagonal `symmetricMatrices.orderedEigenvalues`. -/
lemma exists_orthogonal_diagonalization_with_symmetric_eigenvalue_function
    (Y : 𝕊) :
    ∃ U : Matrix.orthogonalGroup (Fin n) ℝ,
      (Y : Mₙ) = (U : Mₙ) * Matrix.diagonal (symmetricMatrices.orderedEigenvalues Y) * (U : Mₙ)ᵀ := by
  obtain ⟨U, hU, hd⟩ := Y.property.isHermitian.exists_orthogonal_diagonalization
  refine ⟨⟨U, (Matrix.mem_orthogonalGroup_iff _ _).mpr hU⟩, ?_⟩
  change (Y : Mₙ) = U * Matrix.diagonal Y.property.isHermitian.orderedEigenvalues * Uᵀ
  rw [← hd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul,
    Matrix.mul_assoc, hU, Matrix.mul_one]

/-- After diagonalizing `Y` in the ordered eigenvalue basis, the trace pairing with an orthogonal conjugate of `diag x` is the Euclidean pairing with `x` and `symmetricMatrices.orderedEigenvalues Y`. -/
lemma trace_diagonal_mul_eq_dotProduct
    (U : Matrix.orthogonalGroup (Fin n) ℝ) (Y : 𝕊)
    (hY : (Y : Mₙ) = (U : Mₙ) * Matrix.diagonal (symmetricMatrices.orderedEigenvalues Y) * (U : Mₙ)ᵀ)
    (x : Fin n → ℝ) :
    Matrix.trace (((U : Mₙ) * Matrix.diagonal x * (U : Mₙ)ᵀ) * (Y : Mₙ)) =
      dotProduct x (symmetricMatrices.orderedEigenvalues Y) := by
  have hU : ((U : Mₙ)ᵀ * (U : Mₙ)) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (A := (U : Mₙ)) (R := ℝ)).1 U.2
  -- Use the diagonalization of `Y`, cycle the trace, and then evaluate the diagonal trace.
  rw [hY]
  have hmul :
      ((U : Mₙ) * Matrix.diagonal x * (U : Mₙ)ᵀ) *
          ((U : Mₙ) * Matrix.diagonal (symmetricMatrices.orderedEigenvalues Y) * (U : Mₙ)ᵀ) =
        (U : Mₙ) *
          (Matrix.diagonal x * Matrix.diagonal (symmetricMatrices.orderedEigenvalues Y)) *
          (U : Mₙ)ᵀ := by
    calc
      ((U : Mₙ) * Matrix.diagonal x * (U : Mₙ)ᵀ) *
          ((U : Mₙ) * Matrix.diagonal (symmetricMatrices.orderedEigenvalues Y) * (U : Mₙ)ᵀ)
        = (U : Mₙ) * Matrix.diagonal x *
            (((U : Mₙ)ᵀ * (U : Mₙ)) * Matrix.diagonal (symmetricMatrices.orderedEigenvalues Y)) *
            (U : Mₙ)ᵀ := by
              simp [mul_assoc]
      _ = (U : Mₙ) * Matrix.diagonal x * Matrix.diagonal (symmetricMatrices.orderedEigenvalues Y) *
            (U : Mₙ)ᵀ := by
              rw [hU]
              simp
      _ = (U : Mₙ) *
            (Matrix.diagonal x * Matrix.diagonal (symmetricMatrices.orderedEigenvalues Y)) *
            (U : Mₙ)ᵀ := by
              simp [mul_assoc]
  rw [hmul]
  rw [Matrix.trace_mul_cycle (U : Mₙ)
    (Matrix.diagonal x * Matrix.diagonal (symmetricMatrices.orderedEigenvalues Y)) ((U : Mₙ)ᵀ)]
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
function `f ∘ symmetricMatrices.orderedEigenvalues` on real symmetric matrices, viewed through the
Frobenius Riesz map, is the vector-side conjugate composed with the ordered eigenvalue map. -/
theorem spectral_conjugate_formula
    (f : (Fin n → ℝ) → EReal) (hf : IsPermutationSymmetricFunction f) :
    (fun Y : 𝕊 ↦ conjugate_function (f ∘ symmetricMatrices.orderedEigenvalues) ↑(toDualMap ℝ 𝕊 Y)) =
      fun Y : 𝕊 ↦ conjugate_function f (dotProductEquiv ℝ (Fin n) (symmetricMatrices.orderedEigenvalues Y)) :=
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
        (((toDualMap ℝ 𝕊 Y : Module.Dual ℝ 𝕊) X : ℝ) : EReal) - f (symmetricMatrices.orderedEigenvalues X)
          = ((Matrix.trace ((X : Mₙ) * (Y : Mₙ)) : ℝ) : EReal) - f (symmetricMatrices.orderedEigenvalues X) := by
              rw [toDualMap_apply_eq_trace_mul]
        _ ≤ ((dotProduct (symmetricMatrices.orderedEigenvalues X) (symmetricMatrices.orderedEigenvalues Y) : ℝ) : EReal) -
              f (symmetricMatrices.orderedEigenvalues X) := by
              have hfan :
                  (((Matrix.trace ((X : Mₙ) * (Y : Mₙ)) : ℝ) : EReal)) ≤
                    (((dotProduct (symmetricMatrices.orderedEigenvalues X)
                        (symmetricMatrices.orderedEigenvalues Y) : ℝ) : EReal)) := by
                exact_mod_cast
                  fan_inequality_trace_le_dotProduct_symmetric_eigenvalue_function X Y
              simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
                add_le_add_left hfan (-f (symmetricMatrices.orderedEigenvalues X))
        _ ≤ sSup (Set.range fun x : Fin n → ℝ ↦
              (((dotProductEquiv ℝ (Fin n) (symmetricMatrices.orderedEigenvalues Y)) x : ℝ) : EReal) -
                f x) := by
              simpa [dotProductEquiv, dotProduct_comm] using
                (le_sSup (Set.mem_range_self (symmetricMatrices.orderedEigenvalues X)) :
                  ((((dotProductEquiv ℝ (Fin n) (symmetricMatrices.orderedEigenvalues Y))
                      (symmetricMatrices.orderedEigenvalues X) : ℝ) : EReal) -
                      f (symmetricMatrices.orderedEigenvalues X)) ≤
                    sSup (Set.range fun x : Fin n → ℝ ↦
                      (((dotProductEquiv ℝ (Fin n) (symmetricMatrices.orderedEigenvalues Y)) x : ℝ) :
                        EReal) - f x))
    · refine sSup_le ?_
      rintro z ⟨x, rfl⟩
      obtain ⟨U, hY⟩ := exists_orthogonal_diagonalization_with_symmetric_eigenvalue_function Y
      let Z : 𝕊 :=
        ⟨(U : Mₙ) * Matrix.diagonal (descendingRearrangement x) * (U : Mₙ)ᵀ,
          orthogonal_conjugate_diagonal_mem U (descendingRearrangement x)⟩
      have hdot :
          dotProduct x (symmetricMatrices.orderedEigenvalues Y) ≤
            dotProduct (descendingRearrangement x) (symmetricMatrices.orderedEigenvalues Y) :=
        dotProduct_le_dotProduct_descendingRearrangement x
          (symmetricMatrices.orderedEigenvalues Y) (symmetricMatrices.orderedEigenvalues_antitone Y)
      have hsort :
          ((((dotProductEquiv ℝ (Fin n) (symmetricMatrices.orderedEigenvalues Y)) x : ℝ) : EReal) - f x) ≤
            ((((dotProductEquiv ℝ (Fin n) (symmetricMatrices.orderedEigenvalues Y)) (descendingRearrangement x) : ℝ) : EReal) -
              f (descendingRearrangement x)) := by
        -- Sorting increases the linear term against the decreasing eigenvalue vector, while `f`
        -- is unchanged by permutation symmetry.
        rw [hf_desc x]
        have hdotE :
            ((((dotProductEquiv ℝ (Fin n) (symmetricMatrices.orderedEigenvalues Y)) x : ℝ) : EReal)) ≤
              ((((dotProductEquiv ℝ (Fin n) (symmetricMatrices.orderedEigenvalues Y)) (descendingRearrangement x) : ℝ) : EReal)) := by
          simpa [dotProductEquiv, dotProduct_comm] using (show
            dotProduct x (symmetricMatrices.orderedEigenvalues Y) ≤
              dotProduct (descendingRearrangement x) (symmetricMatrices.orderedEigenvalues Y) from hdot)
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
          add_le_add_left hdotE (-f (descendingRearrangement x))
      have htrace :
          Matrix.trace (((U : Mₙ) * Matrix.diagonal (descendingRearrangement x) * (U : Mₙ)ᵀ) * (Y : Mₙ)) =
            dotProduct (descendingRearrangement x) (symmetricMatrices.orderedEigenvalues Y) :=
        trace_diagonal_mul_eq_dotProduct U Y hY (descendingRearrangement x)
      have hspec :
          symmetricMatrices.orderedEigenvalues Z = descendingRearrangement x :=
        orthogonal_diagonal_symmetric_eigenvalue_function_eq_of_antitone U (descendingRearrangement x)
          (descendingRearrangement_antitone x)
      have hpair :
          ((((dotProductEquiv ℝ (Fin n) (symmetricMatrices.orderedEigenvalues Y)) (descendingRearrangement x) : ℝ) : EReal)) =
            (((toDualMap ℝ 𝕊 Y : Module.Dual ℝ 𝕊) Z : ℝ) : EReal) := by
        rw [toDualMap_apply_eq_trace_mul Z Y, htrace]
        simp [dotProductEquiv, dotProduct_comm]
      -- Realize the sorted vector witness by an orthogonal conjugate of a diagonal matrix.
      calc
        ((((dotProductEquiv ℝ (Fin n) (symmetricMatrices.orderedEigenvalues Y)) x : ℝ) : EReal) - f x)
          ≤ ((((dotProductEquiv ℝ (Fin n) (symmetricMatrices.orderedEigenvalues Y)) (descendingRearrangement x) : ℝ) : EReal) -
              f (descendingRearrangement x)) := hsort
        _ = (((toDualMap ℝ 𝕊 Y : Module.Dual ℝ 𝕊) Z : ℝ) : EReal) -
              f (symmetricMatrices.orderedEigenvalues Z) := by
              rw [hpair, ← hspec]
        _ ≤ sSup (Set.range fun X : 𝕊 ↦
              (((toDualMap ℝ 𝕊 Y : Module.Dual ℝ 𝕊) X : ℝ) : EReal) -
                f (symmetricMatrices.orderedEigenvalues X)) := by
              exact le_sSup (Set.mem_range_self Z)

end
