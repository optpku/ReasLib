/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma, ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
-/

module

public import ReasLib.Order.Rearrangement
public import ReasLib.Analysis.Matrix.Diag
public import ReasLib.LinearAlgebra.Matrix.Diag
public import ReasLib.LinearAlgebra.Matrix.OrthogonalGroup
public import ReasLib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Order.Monotone.Monovary

public import ReasLib.Analysis.Matrix.Symmetric
public import ReasLib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
import ReasLib.Analysis.Matrix.EuclideanAction

/-!
# Eigenvalues and spectral formulas for matrices

This module develops orthogonal diagonalization and decreasing eigenvalue
coordinates for real symmetric matrices. It bounds unit-vector quadratic
forms by the largest eigenvalue and gives simultaneous orthogonal
diagonalizations for commuting real symmetric matrices, including formulas
for trace pairings in a common eigenbasis.

The ordered Euclidean eigenbasis of a Hermitian matrix gives diagonal
and rank-one spectral decompositions. The trace of a matrix function is the sum of the
scalar function on the eigenvalues with multiplicity, and the real spectral
radius is the supremum of their absolute values. For real symmetric
matrices the sum of absolute eigenvalues defines the Schatten one norm
and its unit ball.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 7.
* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapters 6 and 7.
* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 4.
-/

@[expose] public section

open scoped BigOperators Matrix Matrix.Norms.Frobenius RealInnerProductSpace
open Matrix Matrix.IsHermitian

noncomputable section

namespace Matrix.IsHermitian

/-- The trace of the functional calculus of a finite Hermitian matrix is the sum of the scalar
function applied to each eigenvalue, counted with multiplicity and embedded in the matrix field. -/
theorem trace_cfc_eq_sum_map_eigenvalues
    {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (hA.cfc f).trace = ∑ i, (RCLike.ofReal (f (hA.eigenvalues i)) : 𝕜) := by
  rw [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  simp only [Function.comp_apply]

/-- The trace of a natural power of a finite Hermitian matrix is the sum of the same powers
of its eigenvalues, counted with multiplicity and embedded in the matrix field. -/
theorem trace_pow_eq_sum_eigenvalue_pow
    {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace = ∑ i, (RCLike.ofReal (hA.eigenvalues i ^ k) : 𝕜) := by
  have hpow : hA.cfc (fun x : ℝ ↦ x ^ k) = A ^ k :=
    (hA.cfc_eq (fun x : ℝ ↦ x ^ k)).symm.trans
      (cfc_pow_id A k (hA : IsSelfAdjoint A))
  rw [← hpow]
  exact hA.trace_cfc_eq_sum_map_eigenvalues (fun x : ℝ ↦ x ^ k)

/-- The spectral radius computed from the real spectrum of a finite Hermitian matrix over an
`RCLike` field, viewed as a real number, is the supremum of the absolute values of its eigenvalues.
In nonzero dimension this is the maximum absolute eigenvalue. -/
theorem toReal_spectralRadius_eq_iSup_abs_eigenvalues
    {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    (spectralRadius ℝ A).toReal = ⨆ i : ι, |hA.eigenvalues i| := by
  rw [spectralRadius_eq_of_unital, hA.spectrum_real_eq_range_eigenvalues, iSup_range]
  rw [ENNReal.toReal_iSup]
  · simp [Real.norm_eq_abs]
  · intro i
    simp

section

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
variable {A : Matrix n n 𝕜} (hA : A.IsHermitian)

/--
The orthonormal eigenbasis of the Euclidean action of a Hermitian matrix, indexed by
`Fin (Fintype.card n)` in the order of `eigenvalues₀`.
-/
noncomputable def eigenvectorBasisToEuclideanLin :
    OrthonormalBasis (Fin (Fintype.card n)) 𝕜 (EuclideanSpace 𝕜 n) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace

/-- A Hermitian matrix acts diagonally on its Euclidean eigenbasis. -/
theorem apply_eigenvectorBasisToEuclideanLin (i : Fin (Fintype.card n)) :
    A.toEuclideanLin (hA.eigenvectorBasisToEuclideanLin i) =
      (hA.eigenvalues₀ i : 𝕜) • hA.eigenvectorBasisToEuclideanLin i := by
  exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).apply_eigenvectorBasis
    finrank_euclideanSpace i

/--
Matrix-form spectral decomposition of a Hermitian matrix in its orthonormal eigenbasis:
the matrix of `A` in that basis is diagonal with the real eigenvalues on the diagonal.
-/
theorem spectral_decomposition_toEuclideanLin :
    let b := hA.eigenvectorBasisToEuclideanLin.toBasis
    A.toEuclideanLin.toMatrix b b =
      Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues₀) := by
  exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).toMatrix_eigenvectorBasis
    finrank_euclideanSpace

/--
Literal rank-one spectral decomposition of a Hermitian matrix:
`A = Σ i, λ_i • vecMulVec u_i (star u_i)`.
-/
theorem eq_sum_eigenvalue_vecMulVec :
    A =
      ∑ i : Fin (Fintype.card n),
        (hA.eigenvalues₀ i : 𝕜) •
          Matrix.vecMulVec (hA.eigenvectorBasisToEuclideanLin i)
            (star (hA.eigenvectorBasisToEuclideanLin i)) := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  calc
    A.toEuclideanLin x =
        A.toEuclideanLin
          (∑ i : Fin (Fintype.card n),
            hA.eigenvectorBasisToEuclideanLin.repr x i •
              hA.eigenvectorBasisToEuclideanLin i) := by
      rw [hA.eigenvectorBasisToEuclideanLin.sum_repr x]
    _ = ∑ i : Fin (Fintype.card n),
          hA.eigenvectorBasisToEuclideanLin.repr x i •
            A.toEuclideanLin (hA.eigenvectorBasisToEuclideanLin i) := by
      simp [map_sum, map_smul]
    _ = ∑ i : Fin (Fintype.card n),
          hA.eigenvectorBasisToEuclideanLin.repr x i •
            ((hA.eigenvalues₀ i : 𝕜) •
              hA.eigenvectorBasisToEuclideanLin i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hA.apply_eigenvectorBasisToEuclideanLin i]
    _ = ∑ i : Fin (Fintype.card n),
          (((hA.eigenvalues₀ i : ℝ) : 𝕜) •
            InnerProductSpace.rankOne 𝕜
              (hA.eigenvectorBasisToEuclideanLin i) (hA.eigenvectorBasisToEuclideanLin i)) x := by
      simp only [OrthonormalBasis.repr_apply_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change
        inner 𝕜 (hA.eigenvectorBasisToEuclideanLin i) x •
            ((hA.eigenvalues₀ i : 𝕜) • hA.eigenvectorBasisToEuclideanLin i) =
          (hA.eigenvalues₀ i : 𝕜) •
            (inner 𝕜 (hA.eigenvectorBasisToEuclideanLin i) x •
              hA.eigenvectorBasisToEuclideanLin i)
      rw [smul_smul, smul_smul]
      exact congrArg (fun c : 𝕜 ↦ c • hA.eigenvectorBasisToEuclideanLin i) (mul_comm _ _)
    _ =
        (∑ i : Fin (Fintype.card n),
          (hA.eigenvalues₀ i : 𝕜) •
            Matrix.vecMulVec (hA.eigenvectorBasisToEuclideanLin i)
              (star (hA.eigenvectorBasisToEuclideanLin i))).toEuclideanLin x := by
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.vecMulVec_star_toEuclideanLin_eq_rankOne]
      rfl

end

end Matrix.IsHermitian

namespace Matrix.IsSymm

universe u

variable {n : Type u} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}

/-- The trace of a finite real symmetric matrix equals the sum of its Hermitian eigenvalues,
indexed by the matrix index type and counted with multiplicity. -/
theorem trace_eq_sum_real_eigenvalues (hA : A.IsSymm) :
    A.trace = ∑ i, (Matrix.isHermitian_iff_isSymm.2 hA).eigenvalues i := by
  simpa using (Matrix.isHermitian_iff_isSymm.2 hA).trace_eq_sum_eigenvalues

end Matrix.IsSymm

/-- Every real symmetric matrix admits an orthogonal diagonalization whose diagonal entries
are its Hermitian eigenvalues. -/
theorem symmetric_matrix_exists_orthogonal_diagonalization
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι ℝ) (hX : X.IsSymm) :
    ∃ U : Matrix.orthogonalGroup ι ℝ,
      X = (U : Matrix ι ι ℝ) * diagonal (hX.isHermitian_of_real.eigenvalues) *
        (U : Matrix ι ι ℝ)ᵀ := by
  let hH : X.IsHermitian := hX.isHermitian_of_real
  refine ⟨hH.eigenvectorUnitary, ?_⟩
  simpa [hH, Unitary.conjStarAlgAut_apply, Matrix.conjTranspose_eq_transpose_of_trivial,
    Function.comp_apply, mul_assoc] using! hH.spectral_theorem

section

variable {n : ℕ}

/-- The Hermitian eigenvalue coordinates of a real symmetric matrix, obtained by Mathlib's
finite-equivalence reindexing of its decreasing spectrum. These coordinates need not be in
decreasing order; `symmetric_eigenvalue_function` supplies the ordered coordinates. -/
noncomputable def symmetricEigenvalues_7_23 (X : symmetricMatrices n) : Fin n → ℝ :=
  (X.property.isHermitian).eigenvalues

/-- Evaluating the Hermitian eigenvalue-coordinate map gives the corresponding entry of the
Hermitian eigenvalue vector of the underlying real symmetric matrix. -/
theorem symmetricEigenvalues_7_23_apply (X : symmetricMatrices n) (i : Fin n) :
    symmetricEigenvalues_7_23 X i = (X.property.isHermitian).eigenvalues i := by
  -- This is the defining evaluation rule for the eigenvalue-coordinate map.
  rfl

/-- The Hermitian eigenvalue coordinates of a real matrix equipped with a symmetry proof,
obtained by viewing it as an element of the symmetric-matrix submodule. The coordinates use
Mathlib's finite-equivalence reindexing and need not be in decreasing order. -/
noncomputable def symmetricEigenvalues
    (X : {A : Matrix (Fin n) (Fin n) ℝ // Matrix.IsSymm A}) : Fin n → ℝ :=
  symmetricEigenvalues_7_23 ⟨X.val, X.property.isHermitian_of_real.isSelfAdjoint⟩

/-- Evaluating the eigenvalue-coordinate map on a symmetry subtype returns the corresponding
Hermitian eigenvalue of the underlying real symmetric matrix. -/
theorem symmetricEigenvalues_apply
    (X : {A : Matrix (Fin n) (Fin n) ℝ // Matrix.IsSymm A}) (i : Fin n) :
    symmetricEigenvalues X i = X.property.isHermitian_of_real.eigenvalues i := by
  -- The Hermitian proofs agree by proof irrelevance, so this is the defining evaluation rule.
  rfl

/-- The eigenvalue function sends a real symmetric matrix to its eigenvalues listed in weakly
decreasing order. -/
noncomputable def symmetric_eigenvalue_function (X : symmetricMatrices n) : Fin n → ℝ :=
  fun i ↦ (X.property.isHermitian).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)

/-- The `i`-th coordinate of `symmetric_eigenvalue_function X` is the `i`-th ordered eigenvalue of
`X`. -/
@[simp] theorem symmetric_eigenvalue_function_apply (X : symmetricMatrices n) (i : Fin n) :
    symmetric_eigenvalue_function X i =
      (X.property.isHermitian).eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) := by
  -- Unfolding the definition exposes the canonical reindexing of the ordered Hermitian spectrum.
  rfl

/-- The coordinates of `symmetric_eigenvalue_function X` are weakly decreasing along the natural
order on `Fin n`. -/
theorem symmetric_eigenvalue_function_antitone (X : symmetricMatrices n) :
    Antitone (symmetric_eigenvalue_function X) := by
  intro i j hij
  -- Rewrite to the canonical ordered spectrum and then reuse mathlib's antitonicity theorem.
  rw [symmetric_eigenvalue_function_apply, symmetric_eigenvalue_function_apply]
  exact (X.property.isHermitian).eigenvalues₀_antitone (by simpa using hij)

/-- The Schatten `1`-norm of a real symmetric matrix is the sum of the absolute values of its
eigenvalues, counted with multiplicity. -/
noncomputable def symmetric_schatten_one_norm (X : symmetricMatrices n) : ℝ :=
  let hX := X.property.isHermitian
  ∑ i, |hX.eigenvalues i|

notation "‖" X "‖ₛ₁" => symmetric_schatten_one_norm X

/-- The Schatten `1`-norm of a symmetric matrix is the sum of the absolute values of its
Hermitian eigenvalues, counted with multiplicity. -/
@[simp] theorem symmetric_schatten_one_norm_apply (X : symmetricMatrices n) :
    symmetric_schatten_one_norm X = ∑ i, |X.property.isHermitian.eigenvalues i| := by
  -- Collapse the defining `let`-binding to the canonical Hermitian structure of `X`.
  simp [symmetric_schatten_one_norm]

/-- The Schatten `1`-norm unit ball consists of the real symmetric matrices with
Schatten `1`-norm at most `1`. -/
def symmetricSchattenOneUnitBall (n : ℕ) :
    Set (selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :=
  {X |
    let hX := (RealSymmetricMatrixSpace.mem_iff_isSymm.mp X.property).isHermitian_of_real
    symmetric_schatten_one_norm ⟨X.val, hX.isSelfAdjoint⟩ ≤ 1}

/-- A real symmetric matrix lies in the Schatten `1`-norm unit ball exactly when
the sum of the absolute values of its eigenvalues, counted with multiplicity, is at most `1`. -/
theorem mem_symmetricSchattenOneUnitBall_iff
    (X : selfAdjointMatricesSubmodule (1 : Matrix (Fin n) (Fin n) ℝ)) :
    X ∈ symmetricSchattenOneUnitBall n ↔
      ∑ i : Fin n,
        |(RealSymmetricMatrixSpace.mem_iff_isSymm.mp X.property).isHermitian_of_real.eigenvalues i|
        ≤ (1 : ℝ) :=
  Iff.rfl

/-- The Schatten `1`-norm of a symmetric matrix is nonnegative. -/
theorem symmetric_schatten_one_norm_nonneg (X : symmetricMatrices n) :
    0 ≤ ‖X‖ₛ₁ := by
  -- Rewrite the norm as a finite sum of absolute values.
  rw [symmetric_schatten_one_norm_apply]
  -- Each term is nonnegative, so the full finite sum is nonnegative.
  exact Finset.sum_nonneg fun i _ => abs_nonneg _

end

variable {n : ℕ} [NeZero n]

/-- `symmetricMaxEigenvalue X` is the largest eigenvalue of the symmetric matrix `X`, using the
canonical descending ordering of the Hermitian spectrum. -/
noncomputable def symmetricMaxEigenvalue (X : symmetricMatrices n) : ℝ :=
  X.property.isHermitian.eigenvalues₀ 0

/-- `symmetricMaxEigenvalue` is the `0`-th entry of the canonical Hermitian eigenvalue list. -/
@[simp] theorem symmetricMaxEigenvalue_eq_eigenvalues (X : symmetricMatrices n) :
    symmetricMaxEigenvalue X = X.property.isHermitian.eigenvalues₀ 0 :=
  rfl

/-- The quadratic form of a symmetric matrix on a unit vector is bounded above by its
largest eigenvalue. -/
theorem quadraticForm_le_symmetricMaxEigenvalue_of_unit
    (Y : symmetricMatrices n) (u : EuclideanSpace ℝ (Fin n)) (hu_norm : ‖u‖ = 1) :
    dotProduct u ((Y : Matrix (Fin n) (Fin n) ℝ) *ᵥ u) ≤ symmetricMaxEigenvalue Y := by
  let T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Y : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin
  let hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr Y.property.isHermitian
  let b : OrthonormalBasis (Fin (Fintype.card (Fin n))) ℝ (EuclideanSpace ℝ (Fin n)) :=
    hT.eigenvectorBasis finrank_euclideanSpace
  let eig : Fin (Fintype.card (Fin n)) → ℝ := hT.eigenvalues finrank_euclideanSpace
  have hAntitone : Antitone eig := hT.eigenvalues_antitone finrank_euclideanSpace
  have hExpand :
      dotProduct u ((Y : Matrix (Fin n) (Fin n) ℝ) *ᵥ u) =
        ∑ i : Fin (Fintype.card (Fin n)), eig i * (b.repr u i) ^ (2 : ℕ) := by
    -- Expand the quadratic form in the orthonormal eigenbasis of the symmetric operator.
    calc
      dotProduct u ((Y : Matrix (Fin n) (Fin n) ℝ) *ᵥ u) = inner ℝ u (T u) := by
        calc
          dotProduct u ((Y : Matrix (Fin n) (Fin n) ℝ) *ᵥ u) =
              dotProduct ((Y : Matrix (Fin n) (Fin n) ℝ) *ᵥ u) u := by
            rw [dotProduct_comm]
          _ = inner ℝ u (T u) := by
            simpa [T] using (EuclideanSpace.inner_eq_star_dotProduct u (T u)).symm
      _ = ∑ i : Fin (Fintype.card (Fin n)), (b.repr u i) * (b.repr (T u) i) := by
        rw [← b.sum_inner_mul_inner u (T u)]
        apply Finset.sum_congr rfl
        intro i hi
        simp [OrthonormalBasis.repr_apply_apply, real_inner_comm]
      _ = ∑ i : Fin (Fintype.card (Fin n)), (b.repr u i) * (eig i * b.repr u i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [show b.repr (T u) i = eig i * b.repr u i by
          simpa [b, eig] using
            hT.eigenvectorBasis_apply_self_apply finrank_euclideanSpace u i]
      _ = ∑ i : Fin (Fintype.card (Fin n)), eig i * (b.repr u i) ^ (2 : ℕ) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
  have hCompare :
      ∑ i : Fin (Fintype.card (Fin n)), eig i * (b.repr u i) ^ (2 : ℕ) ≤
        ∑ i : Fin (Fintype.card (Fin n)), eig 0 * (b.repr u i) ^ (2 : ℕ) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (hAntitone (Fin.zero_le i)) (sq_nonneg _)
  have hCoefficients :
      ∑ i : Fin (Fintype.card (Fin n)), (b.repr u i) ^ (2 : ℕ) = 1 := by
    have hCoeffNorm :
        ∑ i : Fin (Fintype.card (Fin n)), ‖b.repr u i‖ ^ 2 = ‖u‖ ^ 2 := by
      simpa [OrthonormalBasis.repr_apply_apply] using b.sum_sq_norm_inner_right u
    calc
      ∑ i : Fin (Fintype.card (Fin n)), (b.repr u i) ^ (2 : ℕ) =
          ∑ i : Fin (Fintype.card (Fin n)), ‖b.repr u i‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [pow_two, Real.norm_eq_abs]
      _ = ‖u‖ ^ 2 := hCoeffNorm
      _ = 1 := by
        nlinarith [hu_norm]
  have hTop : eig 0 = symmetricMaxEigenvalue Y := by
    rfl
  -- Compare each eigenvalue contribution with the top eigenvalue, then use Parseval.
  calc
    dotProduct u ((Y : Matrix (Fin n) (Fin n) ℝ) *ᵥ u) =
        ∑ i : Fin (Fintype.card (Fin n)), eig i * (b.repr u i) ^ (2 : ℕ) := hExpand
    _ ≤ ∑ i : Fin (Fintype.card (Fin n)), eig 0 * (b.repr u i) ^ (2 : ℕ) := hCompare
    _ = eig 0 * ∑ i : Fin (Fintype.card (Fin n)), (b.repr u i) ^ (2 : ℕ) := by
      rw [Finset.mul_sum]
    _ = eig 0 := by
      rw [hCoefficients, mul_one]
    _ = symmetricMaxEigenvalue Y := hTop

end

section

open Matrix
open scoped BigOperators Matrix

noncomputable section

@[expose] public section

variable {n : ℕ}

/-- The eigenvalue lists of two Hermitian matrices monovary because they
come from the same reindexing of the decreasing `eigenvalues₀` lists. -/
lemma hermitian_eigenvalues_monovary {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : Monovary hA.eigenvalues hB.eigenvalues := by
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  -- The sorted `eigenvalues₀` lists are antitone, hence they monovary.
  have hAB : Monovary hA.eigenvalues₀ hB.eigenvalues₀ :=
    hA.eigenvalues₀_antitone.monovary hB.eigenvalues₀_antitone
  -- Reindexing both lists by the same equivalence preserves monovariance.
  simpa [Matrix.IsHermitian.eigenvalues, e] using! hAB.comp_right e

/-- The Hermitian eigenvalue coordinates differ from the decreasing ordered spectrum by a single
permutation independent of the matrix. -/
lemma exists_ordered_hermitian_eigenvalues_reindex_perm :
    ∃ σ : Equiv.Perm (Fin n), ∀ {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian),
      hA.eigenvalues = symmetric_eigenvalue_function (⟨A, hA.isSelfAdjoint⟩ : symmetricMatrices n) ∘ σ := by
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
  intro A hA
  -- Rewrite both coordinate systems to the same `eigenvalues₀` list.
  ext i
  simp [Matrix.IsHermitian.eigenvalues, symmetric_eigenvalue_function, e, c, Function.comp_def]

/-- Commuting matrices induce commuting linear maps on Euclidean space. -/
lemma matrix_toEuclideanLin_commute_of_commute
    (A B : Matrix (Fin n) (Fin n) ℝ) (hAB : Commute A B) :
    Commute (Matrix.toEuclideanLin A) (Matrix.toEuclideanLin B) := by
  ext v i
  -- Expand both compositions to matrix-vector multiplication and use the matrix commutation.
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hAB.eq]

/-- A real diagonal matrix acts symmetrically on Euclidean space. -/
lemma diagonal_toEuclideanLin_isSymmetric (y : Fin n → ℝ) :
    (Matrix.toEuclideanLin (diagonal y : Matrix (Fin n) (Fin n) ℝ)).IsSymmetric := by
  apply (Matrix.isSymmetric_toEuclideanLin_iff).2
  -- A real diagonal matrix is Hermitian because its conjugate transpose is itself.
  ext i j
  by_cases h : i = j
  · simp [Matrix.diagonal, Matrix.conjTranspose, h]
  · simp [Matrix.diagonal, Matrix.conjTranspose, h, eq_comm]

/-- The ordered conjugate `QOrdᵀ * diagonal xOrd * QOrd` acts
symmetrically on Euclidean space. -/
lemma conjugate_diagonal_toEuclideanLin_isSymmetric (xOrd : Fin n → ℝ) (QOrd : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.toEuclideanLin (QOrdᵀ * diagonal xOrd * QOrd : Matrix (Fin n) (Fin n) ℝ)).IsSymmetric := by
  apply (Matrix.isSymmetric_toEuclideanLin_iff).2
  -- The transpose of `QOrdᵀ * diagonal xOrd * QOrd` returns the same matrix.
  ext i j
  simp [Matrix.conjTranspose, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Once the ordered conjugate commutes with `diagonal yOrd`, the
restriction of the ordered conjugate to any `yOrd`-eigenspace is a symmetric operator. -/
private lemma ordered_y_block_restriction_symmetric
    (xOrd yOrd : Fin n → ℝ) (QOrd : Matrix (Fin n) (Fin n) ℝ)
    (hComm : Commute (QOrdᵀ * diagonal xOrd * QOrd) (diagonal yOrd)) (μ : ℝ) :
    let C := Matrix.toEuclideanLin (QOrdᵀ * diagonal xOrd * QOrd : Matrix (Fin n) (Fin n) ℝ)
    let D := Matrix.toEuclideanLin (diagonal yOrd : Matrix (Fin n) (Fin n) ℝ)
    let hInv : ∀ v ∈ Module.End.eigenspace D μ, C v ∈ Module.End.eigenspace D μ :=
      fun _ hv => Module.End.mapsTo_genEigenspace_of_comm
        (matrix_toEuclideanLin_commute_of_commute _ _ hComm).symm μ 1 hv
    (C.restrict hInv).IsSymmetric := by
  dsimp
  -- This is the invariant-block bridge needed for the blockwise spectral theorem.
  exact symmetric_restrict_eigenspace_of_commute
    (conjugate_diagonal_toEuclideanLin_isSymmetric xOrd QOrd)
    (matrix_toEuclideanLin_commute_of_commute _ _ hComm) μ

/-- After commuting the ordered conjugate with `diagonal yOrd`, one can
diagonalize the ordered conjugate separately on each finite-dimensional `yOrd`-eigenspace and
collect those block eigenbases into a simultaneous orthonormal eigenbasis. -/
private lemma ordered_y_block_collected_simultaneous_basis
    (xOrd yOrd : Fin n → ℝ) (QOrd : Matrix (Fin n) (Fin n) ℝ)
    (hComm : Commute (QOrdᵀ * diagonal xOrd * QOrd) (diagonal yOrd)) :
    let C := Matrix.toEuclideanLin (QOrdᵀ * diagonal xOrd * QOrd : Matrix (Fin n) (Fin n) ℝ)
    let D := Matrix.toEuclideanLin (diagonal yOrd : Matrix (Fin n) (Fin n) ℝ)
    ∃ (b : OrthonormalBasis
        ((μ : Module.End.Eigenvalues D) ×
          Fin (Module.finrank ℝ (Module.End.eigenspace D μ)))
        ℝ (EuclideanSpace ℝ (Fin n)))
      (z : ((μ : Module.End.Eigenvalues D) ×
          Fin (Module.finrank ℝ (Module.End.eigenspace D μ))) → ℝ),
      (∀ a, D (b a) = ((a.1 : Module.End.Eigenvalues D) : ℝ) • b a) ∧
      ∀ a, C (b a) = z a • b a := by
  dsimp
  let hD := diagonal_toEuclideanLin_isSymmetric yOrd
  let hInt := hD.direct_sum_isInternal
  let hOrth := hD.orthogonalFamily_eigenspaces'
  let hInv :
      ∀ μ, ∀ v ∈ Module.End.eigenspace (Matrix.toEuclideanLin (diagonal yOrd : Matrix (Fin n) (Fin n) ℝ)) μ,
        Matrix.toEuclideanLin (QOrdᵀ * diagonal xOrd * QOrd : Matrix (Fin n) (Fin n) ℝ) v ∈
          Module.End.eigenspace (Matrix.toEuclideanLin (diagonal yOrd : Matrix (Fin n) (Fin n) ℝ)) μ :=
    fun μ _ hv =>
      Module.End.mapsTo_genEigenspace_of_comm
        (matrix_toEuclideanLin_commute_of_commute _ _ hComm).symm μ 1 hv
  let Cμ :
      ∀ μ : Module.End.Eigenvalues (Matrix.toEuclideanLin (diagonal yOrd : Matrix (Fin n) (Fin n) ℝ)),
        Module.End.eigenspace (Matrix.toEuclideanLin (diagonal yOrd : Matrix (Fin n) (Fin n) ℝ)) μ →ₗ[ℝ]
          Module.End.eigenspace (Matrix.toEuclideanLin (diagonal yOrd : Matrix (Fin n) (Fin n) ℝ)) μ :=
    fun μ => (Matrix.toEuclideanLin (QOrdᵀ * diagonal xOrd * QOrd : Matrix (Fin n) (Fin n) ℝ)).restrict (hInv μ)
  let hCμ :
      ∀ μ : Module.End.Eigenvalues (Matrix.toEuclideanLin (diagonal yOrd : Matrix (Fin n) (Fin n) ℝ)),
        (Cμ μ).IsSymmetric :=
    fun μ => ordered_y_block_restriction_symmetric xOrd yOrd QOrd hComm μ
  let bμ :
      ∀ μ : Module.End.Eigenvalues (Matrix.toEuclideanLin (diagonal yOrd : Matrix (Fin n) (Fin n) ℝ)),
        OrthonormalBasis
          (Fin (Module.finrank ℝ
            (Module.End.eigenspace (Matrix.toEuclideanLin (diagonal yOrd : Matrix (Fin n) (Fin n) ℝ)) μ)))
          ℝ (Module.End.eigenspace (Matrix.toEuclideanLin (diagonal yOrd : Matrix (Fin n) (Fin n) ℝ)) μ) :=
    fun μ => (hCμ μ).eigenvectorBasis rfl
  let b := hInt.collectedOrthonormalBasis hOrth bμ
  let z :
      ((μ : Module.End.Eigenvalues (Matrix.toEuclideanLin (diagonal yOrd : Matrix (Fin n) (Fin n) ℝ))) ×
          Fin (Module.finrank ℝ
            (Module.End.eigenspace (Matrix.toEuclideanLin (diagonal yOrd : Matrix (Fin n) (Fin n) ℝ)) μ))) →
        ℝ :=
    fun a => (hCμ a.1).eigenvalues rfl a.2
  refine ⟨b, z, ?_, ?_⟩
  · intro a
    -- Each collected basis vector still lies in its original `yOrd`-eigenspace.
    have hmem :
        b a ∈ Module.End.eigenspace (Matrix.toEuclideanLin (diagonal yOrd : Matrix (Fin n) (Fin n) ℝ)) a.1 := by
      simpa [b] using hInt.collectedOrthonormalBasis_mem hOrth bμ a
    simpa using (Module.End.mem_eigenspace_iff.mp hmem)
  · intro a
    -- Inside each `yOrd` block, the chosen basis diagonalizes the restricted ordered conjugate.
    have hb :
        b a =
          (bμ a.1 a.2 :
            Module.End.eigenspace (Matrix.toEuclideanLin (diagonal yOrd : Matrix (Fin n) (Fin n) ℝ)) a.1) := by
      simp [b, DirectSum.IsInternal.collectedOrthonormalBasis]
    have happlySubtype : Cμ a.1 (bμ a.1 a.2) = z a • bμ a.1 a.2 := by
      change Cμ a.1 ((hCμ a.1).eigenvectorBasis rfl a.2) =
          ((hCμ a.1).eigenvalues rfl a.2 : ℝ) • ((hCμ a.1).eigenvectorBasis rfl a.2)
      simpa [bμ, z] using (hCμ a.1).apply_eigenvectorBasis rfl a.2
    simpa [hb, Cμ, z] using congrArg Subtype.val happlySubtype

/-- A symmetric conjugate of a real diagonal matrix commuting with another diagonal matrix
admits a common orthonormal eigenbasis indexed by `Fin n`, with recorded eigenspace labels. -/
lemma ordered_y_block_common_eigenbasis_fin
    (xOrd yOrd : Fin n → ℝ) (QOrd : Matrix (Fin n) (Fin n) ℝ)
    (hComm : Commute (QOrdᵀ * diagonal xOrd * QOrd) (diagonal yOrd)) :
    let C := Matrix.toEuclideanLin (QOrdᵀ * diagonal xOrd * QOrd : Matrix (Fin n) (Fin n) ℝ)
    let D := Matrix.toEuclideanLin (diagonal yOrd : Matrix (Fin n) (Fin n) ℝ)
    ∃ (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
      (z : Fin n → ℝ) (μidx : Fin n → Module.End.Eigenvalues D),
      (∀ i, D (b i) = ((μidx i : Module.End.Eigenvalues D) : ℝ) • b i) ∧
      ∀ i, C (b i) = z i • b i := by
  dsimp
  let C := Matrix.toEuclideanLin (QOrdᵀ * diagonal xOrd * QOrd : Matrix (Fin n) (Fin n) ℝ)
  let D := Matrix.toEuclideanLin (diagonal yOrd : Matrix (Fin n) (Fin n) ℝ)
  let hD := diagonal_toEuclideanLin_isSymmetric yOrd
  let hInt := hD.direct_sum_isInternal
  let hOrth := hD.orthogonalFamily_eigenspaces'
  rcases ordered_y_block_collected_simultaneous_basis xOrd yOrd QOrd hComm with
    ⟨bSigma, zSigma, hDbSigma, hCbSigma⟩
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
    simpa using finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin n)
  let e := hInt.sigmaOrthonormalBasisIndexEquiv hn hOrth
  let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := bSigma.reindex e
  let z : Fin n → ℝ := fun i => zSigma (e.symm i)
  let μidx : Fin n → Module.End.Eigenvalues D := fun i => (e.symm i).1
  refine ⟨b, z, μidx, ?_, ?_⟩
  · intro i
    -- Reindex the sigma-index eigenvalue equation along the canonical `Fin n` equivalence.
    simpa [b, μidx] using hDbSigma (e.symm i)
  · intro i
    -- The same reindexing keeps the ordered conjugate diagonal in the transported basis.
    simpa [b, z] using hCbSigma (e.symm i)

/-- Any orthogonal diagonalization of the ordered conjugate
`QOrdᵀ * diagonal xOrd * QOrd` has the same diagonal multiset as `xOrd`. -/
lemma ordered_simultaneous_diagonal_multiset_eq
    (xOrd z : Fin n → ℝ) (QOrd : Matrix (Fin n) (Fin n) ℝ)
    (hQOrd_left : QOrd * QOrdᵀ = 1)
    (S : Matrix.orthogonalGroup (Fin n) ℝ)
    (hDiag : (QOrdᵀ * diagonal xOrd * QOrd : Matrix (Fin n) (Fin n) ℝ) =
      (S : Matrix (Fin n) (Fin n) ℝ) * diagonal z * ((S : Matrix (Fin n) (Fin n) ℝ)ᵀ)) :
    Multiset.map z Finset.univ.val = Multiset.map xOrd Finset.univ.val := by
  have hS_right : ((S : Matrix (Fin n) (Fin n) ℝ)ᵀ) * (((S : Matrix (Fin n) (Fin n) ℝ)ᵀ)ᵀ) = 1 := by
    -- The transpose of an orthogonal matrix still satisfies the cancellation identity needed by
    -- the characteristic-polynomial comparison.
    simpa using (Matrix.mem_orthogonalGroup_iff' (A := (S : Matrix (Fin n) (Fin n) ℝ)) (R := ℝ)).1 S.2
  have hCharX :
      (QOrdᵀ * diagonal xOrd * QOrd : Matrix (Fin n) (Fin n) ℝ).charpoly = (diagonal xOrd : Matrix (Fin n) (Fin n) ℝ).charpoly :=
    orthogonal_conjugate_diagonal_charpoly_eq xOrd QOrd hQOrd_left
  have hCharZ :
      ((S : Matrix (Fin n) (Fin n) ℝ) * diagonal z * ((S : Matrix (Fin n) (Fin n) ℝ)ᵀ) : Matrix (Fin n) (Fin n) ℝ).charpoly = (diagonal z : Matrix (Fin n) (Fin n) ℝ).charpoly := by
    -- The witness matrix `S` contributes only an orthogonal similarity, so the diagonal part keeps
    -- the same characteristic polynomial.
    simpa using orthogonal_conjugate_diagonal_charpoly_eq z ((S : Matrix (Fin n) (Fin n) ℝ)ᵀ) hS_right
  have hCharDiag : (diagonal z : Matrix (Fin n) (Fin n) ℝ).charpoly = (diagonal xOrd : Matrix (Fin n) (Fin n) ℝ).charpoly := by
    -- Compare both diagonalizations through the common ordered conjugate.
    rw [← hCharZ, ← hDiag, hCharX]
  have hRoots :
      (diagonal z : Matrix (Fin n) (Fin n) ℝ).charpoly.roots = (diagonal xOrd : Matrix (Fin n) (Fin n) ℝ).charpoly.roots := by
    rw [hCharDiag]
  -- For diagonal matrices the characteristic-polynomial roots are exactly the diagonal entries,
  -- counted with multiplicity.
  rw [Matrix.charpoly_diagonal, Polynomial.roots_prod,
    Matrix.charpoly_diagonal, Polynomial.roots_prod] at hRoots
  · simpa using hRoots
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

/-- A common orthonormal eigenbasis for two real matrices produces a
single orthogonal matrix that diagonalizes both matrices with the recorded eigenvalue lists. -/
lemma common_eigenbasis_orthogonal_diagonalization
    (A B : Matrix (Fin n) (Fin n) ℝ)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (z μ : Fin n → ℝ)
    (hA : ∀ i, Matrix.toEuclideanLin A (b i) = z i • b i)
    (hB : ∀ i, Matrix.toEuclideanLin B (b i) = μ i • b i) :
    ∃ S : Matrix.orthogonalGroup (Fin n) ℝ,
      A = (S : Matrix (Fin n) (Fin n) ℝ) * diagonal z * ((S : Matrix (Fin n) (Fin n) ℝ)ᵀ) ∧
      B = (S : Matrix (Fin n) (Fin n) ℝ) * diagonal μ * ((S : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
  have hSorth :
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix b.toBasis ∈
        Matrix.orthogonalGroup (Fin n) ℝ := by
    -- The matrix with columns `b i` is orthogonal because `b` is an orthonormal basis.
    simpa using
      (EuclideanSpace.basisFun (Fin n) ℝ).toMatrix_orthonormalBasis_mem_orthogonal b
  let S : Matrix.orthogonalGroup (Fin n) ℝ :=
    ⟨(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix b.toBasis, hSorth⟩
  refine ⟨S, ?_, ?_⟩
  · have hAS : A * (S : Matrix (Fin n) (Fin n) ℝ) = (S : Matrix (Fin n) (Fin n) ℝ) * diagonal z := by
      ext i j
      -- Read the `j`-th eigenvector equation in the standard coordinates.
      have hAij := congrArg (fun v => v i) (hA j)
      simp [Matrix.toLpLin_apply, Matrix.mul_apply, Matrix.diagonal, S,
        Module.Basis.toMatrix_apply] at hAij ⊢
      simpa [mul_comm, mul_left_comm, mul_assoc] using! hAij
    have hSleft : (S : Matrix (Fin n) (Fin n) ℝ) * ((S : Matrix (Fin n) (Fin n) ℝ)ᵀ) = 1 :=
      (Matrix.mem_orthogonalGroup_iff (A := (S : Matrix (Fin n) (Fin n) ℝ)) (R := ℝ)).1 S.2
    -- Multiply by `Sᵀ` on the right to turn the eigenvector relation into a diagonalization.
    calc
      A = A * 1 := by simp
      _ = A * ((S : Matrix (Fin n) (Fin n) ℝ) * ((S : Matrix (Fin n) (Fin n) ℝ)ᵀ)) := by rw [hSleft]
      _ = (A * (S : Matrix (Fin n) (Fin n) ℝ)) * ((S : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by simp [Matrix.mul_assoc]
      _ = (S : Matrix (Fin n) (Fin n) ℝ) * diagonal z * ((S : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by rw [hAS]
  · have hBS : B * (S : Matrix (Fin n) (Fin n) ℝ) = (S : Matrix (Fin n) (Fin n) ℝ) * diagonal μ := by
      ext i j
      -- The same basis diagonalizes the second matrix with the eigenvalue list `μ`.
      have hBij := congrArg (fun v => v i) (hB j)
      simp [Matrix.toLpLin_apply, Matrix.mul_apply, Matrix.diagonal, S,
        Module.Basis.toMatrix_apply] at hBij ⊢
      simpa [mul_comm, mul_left_comm, mul_assoc] using! hBij
    have hSleft : (S : Matrix (Fin n) (Fin n) ℝ) * ((S : Matrix (Fin n) (Fin n) ℝ)ᵀ) = 1 :=
      (Matrix.mem_orthogonalGroup_iff (A := (S : Matrix (Fin n) (Fin n) ℝ)) (R := ℝ)).1 S.2
    -- Reuse the same orthogonal basis matrix for the second diagonalization.
    calc
      B = B * 1 := by simp
      _ = B * ((S : Matrix (Fin n) (Fin n) ℝ) * ((S : Matrix (Fin n) (Fin n) ℝ)ᵀ)) := by rw [hSleft]
      _ = (B * (S : Matrix (Fin n) (Fin n) ℝ)) * ((S : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by simp [Matrix.mul_assoc]
      _ = (S : Matrix (Fin n) (Fin n) ℝ) * diagonal μ * ((S : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by rw [hBS]

/-- Once two matrices are diagonalized by the same orthogonal matrix,
their trace pairing is the dot product of the two diagonal lists. -/
lemma common_eigenbasis_trace_eq_dotProduct
    (A B : Matrix (Fin n) (Fin n) ℝ)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (z μ : Fin n → ℝ)
    (hA : ∀ i, Matrix.toEuclideanLin A (b i) = z i • b i)
    (hB : ∀ i, Matrix.toEuclideanLin B (b i) = μ i • b i) :
    trace (A * B) = dotProduct z μ := by
  obtain ⟨S, hDiagA, hDiagB⟩ :=
    common_eigenbasis_orthogonal_diagonalization A B b z μ hA hB
  have hS : ((S : Matrix (Fin n) (Fin n) ℝ)ᵀ * (S : Matrix (Fin n) (Fin n) ℝ)) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (A := (S : Matrix (Fin n) (Fin n) ℝ)) (R := ℝ)).1 S.2
  -- Substitute the common orthogonal diagonalizations and cancel the middle factor `Sᵀ S`.
  conv_lhs => rw [hDiagA, hDiagB]
  rw [show (((S : Matrix (Fin n) (Fin n) ℝ) * diagonal z * (S : Matrix (Fin n) (Fin n) ℝ)ᵀ) *
      ((S : Matrix (Fin n) (Fin n) ℝ) * diagonal μ * (S : Matrix (Fin n) (Fin n) ℝ)ᵀ))
      = (S : Matrix (Fin n) (Fin n) ℝ) * (diagonal z * diagonal μ) * (S : Matrix (Fin n) (Fin n) ℝ)ᵀ by
        calc
          (((S : Matrix (Fin n) (Fin n) ℝ) * diagonal z * (S : Matrix (Fin n) (Fin n) ℝ)ᵀ) * ((S : Matrix (Fin n) (Fin n) ℝ) * diagonal μ * (S : Matrix (Fin n) (Fin n) ℝ)ᵀ))
            = (S : Matrix (Fin n) (Fin n) ℝ) * diagonal z * (((S : Matrix (Fin n) (Fin n) ℝ)ᵀ * (S : Matrix (Fin n) (Fin n) ℝ)) * diagonal μ) * (S : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
                simp [Matrix.mul_assoc]
          _ = (S : Matrix (Fin n) (Fin n) ℝ) * (diagonal z * diagonal μ) * (S : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
                simp [hS, Matrix.mul_assoc]]
  rw [Matrix.trace_mul_cycle (S : Matrix (Fin n) (Fin n) ℝ) (diagonal z * diagonal μ) ((S : Matrix (Fin n) (Fin n) ℝ)ᵀ)]
  simp [hS, Matrix.trace_diagonal, dotProduct]

/-- If `diagonal yOrd` is diagonalized by an orthogonal matrix `S` with
diagonal entries `μ`, then the `j`-th column of `S` is supported on the `yOrd`-fiber of `μ j`. -/
lemma ordered_common_diagonalizer_column_support_on_y_fiber
    (yOrd μ : Fin n → ℝ)
    (S : Matrix.orthogonalGroup (Fin n) ℝ)
    (hDiagD : (diagonal yOrd : Matrix (Fin n) (Fin n) ℝ) = (S : Matrix (Fin n) (Fin n) ℝ) * diagonal μ * ((S : Matrix (Fin n) (Fin n) ℝ)ᵀ)) :
    ∀ i j : Fin n, yOrd i ≠ μ j → (S : Matrix (Fin n) (Fin n) ℝ) i j = 0 := by
  have hSright : ((S : Matrix (Fin n) (Fin n) ℝ)ᵀ * (S : Matrix (Fin n) (Fin n) ℝ)) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (A := (S : Matrix (Fin n) (Fin n) ℝ)) (R := ℝ)).1 S.2
  have hMul :
      (diagonal yOrd : Matrix (Fin n) (Fin n) ℝ) * (S : Matrix (Fin n) (Fin n) ℝ) = (S : Matrix (Fin n) (Fin n) ℝ) * diagonal μ := by
    -- Multiply the diagonalization on the right by `S` so the orthogonal cancellation isolates the
    -- diagonal eigenvalue relation for the columns of `S`.
    calc
      (diagonal yOrd : Matrix (Fin n) (Fin n) ℝ) * (S : Matrix (Fin n) (Fin n) ℝ)
        = ((S : Matrix (Fin n) (Fin n) ℝ) * diagonal μ * (S : Matrix (Fin n) (Fin n) ℝ)ᵀ) * (S : Matrix (Fin n) (Fin n) ℝ) := by rw [hDiagD]
      _ = (S : Matrix (Fin n) (Fin n) ℝ) * diagonal μ * (((S : Matrix (Fin n) (Fin n) ℝ)ᵀ) * (S : Matrix (Fin n) (Fin n) ℝ)) := by
            simp [Matrix.mul_assoc]
      _ = (S : Matrix (Fin n) (Fin n) ℝ) * diagonal μ := by simp [hSright, Matrix.mul_assoc]
  intro i j hij
  have hijEntry : ((diagonal yOrd : Matrix (Fin n) (Fin n) ℝ) * (S : Matrix (Fin n) (Fin n) ℝ)) i j = ((S : Matrix (Fin n) (Fin n) ℝ) * diagonal μ) i j := by
    simpa using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hMul
  have hEq :
      yOrd i * (S : Matrix (Fin n) (Fin n) ℝ) i j = (S : Matrix (Fin n) (Fin n) ℝ) i j * μ j := by
    -- Reading the `(i,j)` entry gives the scalar eigenvalue equation for the `j`-th column.
    simpa [Matrix.mul_apply, Matrix.diagonal, Finset.mul_sum] using hijEntry
  have hEq' : (S : Matrix (Fin n) (Fin n) ℝ) i j * yOrd i = (S : Matrix (Fin n) (Fin n) ℝ) i j * μ j := by
    simpa [mul_comm] using hEq
  have hZero : (S : Matrix (Fin n) (Fin n) ℝ) i j * (yOrd i - μ j) = 0 := by
    calc
      (S : Matrix (Fin n) (Fin n) ℝ) i j * (yOrd i - μ j)
        = (S : Matrix (Fin n) (Fin n) ℝ) i j * yOrd i - (S : Matrix (Fin n) (Fin n) ℝ) i j * μ j := by ring
      _ = 0 := by rw [hEq', sub_self]
  rcases mul_eq_zero.mp hZero with hEntry | hCoeff
  · exact hEntry
  · exact (hij <| sub_eq_zero.mp hCoeff).elim

/-- Reindexing a common eigenbasis by the decreasing lexicographic order
of `(μ, z)` produces a common orthogonal diagonalizer whose `D`-diagonal is exactly `yOrd`, while
the `C`-diagonal is already antitone inside each equal-`yOrd` block. -/
lemma ordered_reindexed_common_diagonalization
    (C D : Matrix (Fin n) (Fin n) ℝ)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (z μ yOrd : Fin n → ℝ)
    (hyOrd_antitone : Antitone yOrd)
    (hDb : ∀ i, Matrix.toEuclideanLin D (b i) = μ i • b i)
    (hCb : ∀ i, Matrix.toEuclideanLin C (b i) = z i • b i)
    (hμMultiset : Multiset.map μ Finset.univ.val = Multiset.map yOrd Finset.univ.val) :
    ∃ (SOrd : Matrix.orthogonalGroup (Fin n) ℝ) (zOrd : Fin n → ℝ),
      C = (SOrd : Matrix (Fin n) (Fin n) ℝ) * diagonal zOrd * ((SOrd : Matrix (Fin n) (Fin n) ℝ)ᵀ) ∧
      D = (SOrd : Matrix (Fin n) (Fin n) ℝ) * diagonal yOrd * ((SOrd : Matrix (Fin n) (Fin n) ℝ)ᵀ) ∧
      Multiset.map zOrd Finset.univ.val = Multiset.map z Finset.univ.val ∧
      ∀ ⦃i j : Fin n⦄, i ≤ j → yOrd i = yOrd j → zOrd i ≥ zOrd j := by
  let key : Fin n → Lex (OrderDual ℝ × OrderDual ℝ) :=
    fun i ↦ toLex (OrderDual.toDual (μ i), OrderDual.toDual (z i))
  let τ : Equiv.Perm (Fin n) := Tuple.sort key
  let zOrd : Fin n → ℝ := z ∘ τ
  have hμAntitone : Antitone (μ ∘ τ) := by
    intro i j hij
    -- The first coordinate of the lexicographically sorted key is decreasing.
    have hmono : key (τ i) ≤ key (τ j) := (Tuple.monotone_sort key) hij
    rcases Prod.Lex.toLex_le_toLex.mp hmono with hlt | hEq
    · simpa using le_of_lt hlt
    · simpa using hEq.1.symm.ge
  have hμ_sorted : μ ∘ τ = yOrd := by
    -- The sorted `μ`-tuple and `yOrd` are antitone representatives of the same multiset.
    refine antitone_eq_of_multiset_eq hμAntitone hyOrd_antitone ?_
    exact (multiset_map_comp_perm μ τ).trans hμMultiset
  let bOrd : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := b.reindex τ.symm
  obtain ⟨SOrd, hDiagCOrd, hDiagDOrd⟩ :=
    common_eigenbasis_orthogonal_diagonalization C D bOrd zOrd yOrd
      (by
        intro i
        -- Reindex the common `C`-eigenbasis along the lexicographic sort.
        simpa [bOrd, zOrd] using hCb (τ i))
      (by
        intro i
        -- The same reindexing turns the `D`-eigenvalue list into the theorem-order tuple `yOrd`.
        have hμi : μ (τ i) = yOrd i := by
          simpa [Function.comp_apply] using congrFun hμ_sorted i
        simpa [bOrd, hμi] using hDb (τ i))
  refine ⟨SOrd, zOrd, hDiagCOrd, hDiagDOrd, multiset_map_comp_perm z τ, ?_⟩
  intro i j hij hEq
  -- The second coordinate of the sorted lexicographic key orders `zOrd` inside each equal block.
  have hmono : key (τ i) ≤ key (τ j) := (Tuple.monotone_sort key) hij
  rcases Prod.Lex.toLex_le_toLex.mp hmono with hlt | hLex
  · exfalso
    have hμi : μ (τ i) = yOrd i := by
      simpa [Function.comp_apply] using congrFun hμ_sorted i
    have hμj : μ (τ j) = yOrd j := by
      simpa [Function.comp_apply] using congrFun hμ_sorted j
    have hylt : yOrd j < yOrd i := by
      simpa [hμi, hμj] using hlt
    have hneq : yOrd j ≠ yOrd i := ne_of_lt hylt
    exact hneq hEq.symm
  · simpa [zOrd] using hLex.2

/-- For an orthogonal diagonalizer supported on equal-value fibers of an antitone sequence,
the trace against a strict-prefix matrix equals the corresponding sum of diagonal entries. -/
lemma ordered_reindexed_common_diagonalizer_prefix_trace
    (C : Matrix (Fin n) (Fin n) ℝ) (zOrd yOrd : Fin n → ℝ)
    (SOrd : Matrix.orthogonalGroup (Fin n) ℝ)
    (hDiagCOrd : C = (SOrd : Matrix (Fin n) (Fin n) ℝ) * diagonal zOrd * ((SOrd : Matrix (Fin n) (Fin n) ℝ)ᵀ))
    (hyOrd_antitone : Antitone yOrd)
    (hSupportOrd : ∀ i j : Fin n, yOrd i ≠ yOrd j → (SOrd : Matrix (Fin n) (Fin n) ℝ) i j = 0)
    (m : Fin n) (hm : (m : ℕ) + 1 < n)
    (hgapY : yOrd m > yOrd ⟨m.1 + 1, hm⟩) :
    trace (C * diagonal (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0)) =
      dotProduct zOrd (fun i => if i ≤ m then (1 : ℝ) else 0) := by
  let e : Fin n → ℝ := fun i => if i ≤ m then (1 : ℝ) else 0
  have hComm :
      Commute (diagonal e) (SOrd : Matrix (Fin n) (Fin n) ℝ) :=
    strict_cut_prefix_projector_commutes_with_supported_matrix
      yOrd (SOrd : Matrix (Fin n) (Fin n) ℝ) hyOrd_antitone hSupportOrd m hm hgapY
  have hS_right : ((SOrd : Matrix (Fin n) (Fin n) ℝ)ᵀ) * (SOrd : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (A := (SOrd : Matrix (Fin n) (Fin n) ℝ)) (R := ℝ)).1 SOrd.2
  have hConj :
      ((SOrd : Matrix (Fin n) (Fin n) ℝ)ᵀ) * diagonal e * (SOrd : Matrix (Fin n) (Fin n) ℝ) = diagonal e := by
    calc
      ((SOrd : Matrix (Fin n) (Fin n) ℝ)ᵀ) * diagonal e * (SOrd : Matrix (Fin n) (Fin n) ℝ)
          = (SOrd : Matrix (Fin n) (Fin n) ℝ)ᵀ * (diagonal e * (SOrd : Matrix (Fin n) (Fin n) ℝ)) := by
              simp [Matrix.mul_assoc]
      _ = (SOrd : Matrix (Fin n) (Fin n) ℝ)ᵀ * ((SOrd : Matrix (Fin n) (Fin n) ℝ) * diagonal e) := by
            rw [hComm.eq]
      _ = (((SOrd : Matrix (Fin n) (Fin n) ℝ)ᵀ) * (SOrd : Matrix (Fin n) (Fin n) ℝ)) * diagonal e := by
            simp [Matrix.mul_assoc]
      _ = diagonal e := by simp [hS_right]
  -- Commute the strict prefix projector through the orthogonal diagonalization of `C`.
  calc
    trace (C * diagonal e)
      = trace (((SOrd : Matrix (Fin n) (Fin n) ℝ) * diagonal zOrd * ((SOrd : Matrix (Fin n) (Fin n) ℝ)ᵀ)) * diagonal e) := by
          rw [hDiagCOrd]
    _ = trace ((SOrd : Matrix (Fin n) (Fin n) ℝ) * diagonal zOrd * (((SOrd : Matrix (Fin n) (Fin n) ℝ)ᵀ) * diagonal e)) := by
          simp [Matrix.mul_assoc]
    _ = trace ((((SOrd : Matrix (Fin n) (Fin n) ℝ)ᵀ) * diagonal e) * (SOrd : Matrix (Fin n) (Fin n) ℝ) * diagonal zOrd) := by
          rw [Matrix.trace_mul_cycle (SOrd : Matrix (Fin n) (Fin n) ℝ) (diagonal zOrd) (((SOrd : Matrix (Fin n) (Fin n) ℝ)ᵀ) * diagonal e)]
    _ = trace ((((SOrd : Matrix (Fin n) (Fin n) ℝ)ᵀ) * diagonal e * (SOrd : Matrix (Fin n) (Fin n) ℝ)) * diagonal zOrd) := by
          simp [Matrix.mul_assoc]
    _ = trace (diagonal e * diagonal zOrd) := by
          rw [hConj]
    _ = dotProduct zOrd e := by
          simp [Matrix.trace_diagonal, dotProduct, e, mul_comm]

end

end
