/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.MvPolynomial.Semialgebraic.Projection
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.Sum

/-!
# Semialgebraic loci of real matrices

The positive semidefinite cone, the Stiefel locus of matrices with orthonormal
columns, and the loci of bounded or fixed rank are semialgebraic in the matrix
entries. Positive semidefiniteness is expressed by symmetry and nonnegativity
of the quadratic form on every vector. Orthonormality is expressed by the
entries of the column Gram matrix, and rank bounds use factorizations through
finite coordinate spaces.
-/

public section

open scoped BigOperators

universe u v

/-- The cone of real positive semidefinite matrices is semialgebraic
in the matrix entries. -/
theorem Matrix.isSemialgebraic_posSemidef {rows : Type u} [Finite rows] :
    Set.isSemialgebraic {entries : rows × rows → ℝ |
      (Matrix.of (Equiv.curry rows rows ℝ entries)).PosSemidef} := by
  cases nonempty_fintype rows
  -- Symmetry is a family of entry equations; the quadratic form must never be negative.
  have hSym := Set.isSemialgebraic_of_equations (fun ij : rows × rows ↦
    (MvPolynomial.X (ij.2, ij.1) - MvPolynomial.X ij : MvPolynomial (rows × rows) ℝ))
  let p : MvPolynomial (Sum (rows × rows) rows) ℝ :=
    ∑ i, MvPolynomial.X (.inr i) *
      ∑ j, MvPolynomial.X (.inl (i, j)) * MvPolynomial.X (.inr j)
  have hNeg := Set.isSemialgebraic_of_strict_test p
  have hNonneg := Set.isSemialgebraic_forall_block (Set.isSemialgebraic_binary hNeg hNeg (fun q _ ↦ ¬q))
  refine (Set.isSemialgebraic_binary hSym hNonneg And).congr ?_
  intro x
  simp only [Set.mem_ofPred_eq, posSemidef_iff_dotProduct_mulVec, isHermitian_iff_isSymm,
    IsSymm.ext_iff, p, MvPolynomial.eval_sub, MvPolynomial.eval_X, sub_eq_zero, Prod.forall,
    map_sum, map_mul, Sum.elim_inl, Sum.elim_inr, not_lt, dotProduct, mulVec,
    Pi.star_apply, star_trivial]
  rfl

/-- The real Stiefel locus of matrices with orthonormal columns is
semialgebraic in the matrix entries. -/
theorem Matrix.isSemialgebraic_stiefel {rows : Type u} {cols : Type v}
    [Fintype rows] [Finite cols] [DecidableEq cols] :
    Set.isSemialgebraic {entries : rows × cols → ℝ |
      let mat := Matrix.of (Equiv.curry rows cols ℝ entries)
      mat.transpose * mat = 1} := by
  -- Each entry of the column Gram matrix must equal the corresponding identity entry.
  let p (jk : cols × cols) : MvPolynomial (rows × cols) ℝ :=
    (∑ i, MvPolynomial.X (i, jk.1) * MvPolynomial.X (i, jk.2)) -
      MvPolynomial.C ((1 : Matrix cols cols ℝ) jk.1 jk.2)
  convert Set.isSemialgebraic_of_equations p using 1
  ext entries
  simp only [Set.mem_ofPred_eq, p, MvPolynomial.eval_sub, map_sum, map_mul,
    MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero, Prod.forall]
  exact Matrix.ext_iff.symm

/-- A matrix factors through a coordinate space of dimension its rank. -/
private lemma Matrix.exists_rankFactorization {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℝ) : ∃ B : Matrix m (Fin A.rank) ℝ, ∃ C : Matrix (Fin A.rank) n ℝ,
      A = B * C := by
  classical
  cases nonempty_fintype m
  -- Corestrict the linear map to its range and express both maps in chosen bases.
  let bm := Pi.basisFun ℝ m
  let bn := Pi.basisFun ℝ n
  let f := Matrix.toLin bn bm A
  let V := LinearMap.range f
  have hr : Module.finrank ℝ V = A.rank := (A.rank_eq_finrank_range_toLin bm bn).symm
  let b := Module.finBasisOfFinrankEq ℝ V hr
  refine ⟨LinearMap.toMatrix b bm V.subtype, LinearMap.toMatrix bn b f.rangeRestrict, ?_⟩
  rw [← LinearMap.toMatrix_comp]
  have he : V.subtype.comp f.rangeRestrict = f := rfl
  rw [he]
  exact (LinearMap.toMatrix_toLin bn bm A).symm

/-- Matrices factoring through a fixed finite coordinate space
form a semialgebraic set. -/
private lemma semialgebraicRankFactor {m n : Type*} [Finite m] [Finite n] (r : ℕ) :
    Set.isSemialgebraic {x : m × n → ℝ | ∃ B : Matrix m (Fin r) ℝ, ∃ C : Matrix (Fin r) n ℝ,
      Matrix.of (Equiv.curry m n ℝ x) = B * C} := by
  -- The equations are the entrywise identities for matrix multiplication.
  let p (ij : m × n) : MvPolynomial (Sum (m × n) (Sum (m × Fin r) (Fin r × n))) ℝ :=
    MvPolynomial.X (.inl ij) - ∑ k,
      MvPolynomial.X (.inr (.inl (ij.1, k))) * MvPolynomial.X (.inr (.inr (k, ij.2)))
  refine (Set.isSemialgebraic_exists_block (Set.isSemialgebraic_of_equations p)).congr ?_
  intro x
  simp only [Set.mem_ofPred_eq, p, MvPolynomial.eval_sub, map_sum, map_mul, MvPolynomial.eval_X,
    Sum.elim_inl, Sum.elim_inr, sub_eq_zero, Prod.forall, ← Matrix.ext_iff, Matrix.mul_apply]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨Matrix.of (fun i k ↦ y (.inl (i, k))), Matrix.of (fun k j ↦ y (.inr (k, j))), hy⟩
  · rintro ⟨B, C, h⟩
    exact ⟨Sum.elim (fun ik ↦ B ik.1 ik.2) (fun kj ↦ C kj.1 kj.2), h⟩

/-- The rank-at-most locus is the finite union of factorization
loci through dimensions at most its rank bound. -/
lemma Matrix.isSemialgebraic_rank_le {m n : Type*} [Finite m] [Fintype n] (r : ℕ) :
    Set.isSemialgebraic {x : m × n → ℝ | (Matrix.of (Equiv.curry m n ℝ x)).rank ≤ r} := by
  -- Use the actual rank for the forward factorization, and bound the rank of a product.
  have h := Set.isSemialgebraic_of_finite_predicates
    (fun s : Fin (r + 1) ↦ fun x : m × n → ℝ ↦ ∃ B : Matrix m (Fin s) ℝ,
      ∃ C : Matrix (Fin s) n ℝ, Matrix.of (Equiv.curry m n ℝ x) = B * C)
    (fun s ↦ semialgebraicRankFactor s.val) (fun P ↦ ∃ s, P s)
  refine h.congr ?_
  intro x
  constructor
  · rintro ⟨s, B, C, e⟩
    simp only [Set.mem_ofPred_eq, e]
    have hWidth : B.rank ≤ s.val := by
      simpa only [Fintype.card_fin] using B.rank_le_card_width
    exact (Matrix.rank_mul_le_left B C).trans (hWidth.trans (Nat.le_of_lt_succ s.isLt))
  · intro hx
    exact ⟨⟨_, Nat.lt_succ_of_le hx⟩, (Matrix.of (Equiv.curry m n ℝ x)).exists_rankFactorization⟩

/-- The locus of real matrices of a fixed rank is semialgebraic
in the matrix entries. -/
theorem Matrix.isSemialgebraic_rank {rows : Type u} {cols : Type v} [Finite rows] [Fintype cols]
    (targetRank : ℕ) :
    Set.isSemialgebraic {entries : rows × cols → ℝ |
      (Matrix.of (Equiv.curry rows cols ℝ entries)).rank = targetRank} := by
  -- Subtract the lower-rank locus, except at rank zero where there are no lower ranks.
  cases targetRank with
  | zero => simpa only [Nat.le_zero] using (Matrix.isSemialgebraic_rank_le (m := rows) (n := cols) 0)
  | succ r =>
    refine (Set.isSemialgebraic_binary (Matrix.isSemialgebraic_rank_le (r + 1)) (Matrix.isSemialgebraic_rank_le r)
      (fun P Q ↦ P ∧ ¬Q)).congr ?_
    intro x
    simp only [Set.mem_ofPred_eq]
    omega
