/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib

/-!
# Nonnegative matrix rank

The nonnegative rank of a finite nonnegative matrix is the least inner dimension
of a factorization into two entrywise nonnegative matrices. Equivalently, it is
the least number of outer products of nonnegative vectors whose sum is the matrix.

Row and column permutations and positive row and column scalings preserve
nonnegative rank.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014),
  Section 4.10.
-/

public section

open scoped Matrix

namespace Matrix

/-- Matrix inequality compares corresponding entries. -/
instance instPointwiseLE {m n R : Type*} [LE R] : LE (Matrix m n R) :=
  inferInstanceAs (LE (m → n → R))

/-- The preorder on matrix entries induces the pointwise preorder on matrices. -/
instance instPointwisePreorder {m n R : Type*} [Preorder R] : Preorder (Matrix m n R) :=
  inferInstanceAs (Preorder (m → n → R))

/-- The partial order on matrix entries induces the pointwise partial order on matrices. -/
instance instPointwisePartialOrder {m n R : Type*} [PartialOrder R] : PartialOrder (Matrix m n R) :=
  inferInstanceAs (PartialOrder (m → n → R))

/-- Entrywise-nonnegative matrices. -/
abbrev Nonnegative (m n : Type*) (R : Type*) [Zero R] [LE R] := {S : Matrix m n R // 0 ≤ S}

end Matrix

section PreorderSemiring

variable {m n R : Type*} [Semiring R] [Preorder R]

/-- A size-`t` nonnegative factorization of `S` decomposes it through `Fin t` with both factors entrywise nonnegative. -/
def has_nonnegative_rank_factorization
    (S : Matrix m n R)
    (t : ℕ) : Prop :=
  ∃ F : Matrix m (Fin t) R, ∃ W : Matrix (Fin t) n R,
    0 ≤ F ∧
    0 ≤ W ∧
    S = F * W

/-- Unfolding the nonnegative factorization predicate exposes its two factors and product equation. -/
theorem has_nonnegative_rank_factorization_iff
    {S : Matrix m n R}
    {t : ℕ} :
    has_nonnegative_rank_factorization S t ↔
      ∃ F : Matrix m (Fin t) R,
        ∃ W : Matrix (Fin t) n R,
          0 ≤ F ∧
          0 ≤ W ∧
          S = F * W :=
  Iff.rfl

end PreorderSemiring

section ZeroLEOneClass

variable {m n R : Type*} [Finite n] [Semiring R] [Preorder R] [ZeroLEOneClass R]

/-- An entrywise-nonnegative matrix admits a factorization of size `Nat.card n` using itself and the identity. -/
theorem has_nonnegative_rank_factorization_self
    (S : Matrix.Nonnegative m n R) :
    has_nonnegative_rank_factorization (S : Matrix m n R) (Nat.card n) := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  let e : n ≃ Fin (Nat.card n) := Finite.equivFin n
  refine ⟨(S : Matrix m n R).reindex (Equiv.refl _) e,
    (1 : Matrix n n R).reindex e (Equiv.refl _), ?_, ?_, ?_⟩
  · intro i j
    simpa [e, Matrix.reindex_apply] using S.2 i (e.symm j)
  · intro i j
    by_cases h : e.symm i = j <;> simp [Matrix.reindex_apply, Matrix.one_apply, h]
  · have hrew :
        (S : Matrix m n R).reindex (Equiv.refl _) e * (1 : Matrix n n R).reindex e (Equiv.refl _)
          = S := by
        simpa [e, Matrix.reindex_apply] using
          (Matrix.submatrix_mul_equiv (S : Matrix m n R) (1 : Matrix n n R) id e.symm id)
    simpa using hrew.symm

/-- The set of admissible factorization sizes is nonempty for an entrywise-nonnegative matrix. -/
theorem has_nonnegative_rank_factorization_nonempty
    (S : Matrix.Nonnegative m n R) :
    {t : ℕ | has_nonnegative_rank_factorization (S : Matrix m n R) t}.Nonempty := by
  exact ⟨Nat.card n, has_nonnegative_rank_factorization_self S⟩

/-- The nonnegative rank is the least size of a nonnegative factorization. -/
noncomputable def nonnegative_rank
    (S : Matrix.Nonnegative m n R)
    : ℕ :=
  sInf {t : ℕ | has_nonnegative_rank_factorization (S : Matrix m n R) t}

namespace NonnegativeRankNotation

scoped notation "rank₊ " S:arg => nonnegative_rank S

end NonnegativeRankNotation

open scoped NonnegativeRankNotation

/-- The rank notation unfolds to the infimum of admissible factorization sizes. -/
theorem nonnegative_rank_eq_sInf
    {S : Matrix.Nonnegative m n R} :
    rank₊ S =
      sInf {t : ℕ | has_nonnegative_rank_factorization (S : Matrix m n R) t} :=
  by
    unfold nonnegative_rank
    rfl

/-- The nonnegative rank is a least admissible factorization size. -/
theorem nonnegative_rank_isLeast
    (S : Matrix.Nonnegative m n R) :
    IsLeast
      {t : ℕ | has_nonnegative_rank_factorization (S : Matrix m n R) t}
      (rank₊ S) := by
  change IsLeast
      {t : ℕ | has_nonnegative_rank_factorization (S : Matrix m n R) t}
      (sInf {t : ℕ | has_nonnegative_rank_factorization (S : Matrix m n R) t})
  refine ⟨?_, ?_⟩
  · simpa using
      (Nat.sInf_mem (has_nonnegative_rank_factorization_nonempty S) :
        sInf {t : ℕ | has_nonnegative_rank_factorization (S : Matrix m n R) t} ∈
          {t : ℕ | has_nonnegative_rank_factorization (S : Matrix m n R) t})
  · intro t ht
    simpa using
      (Nat.sInf_le ht :
        sInf {u : ℕ | has_nonnegative_rank_factorization (S : Matrix m n R) u} ≤ t)

/-- Any admissible factorization size bounds the nonnegative rank from above. -/
theorem nonnegative_rank_le_of_has_nonnegative_rank_factorization
    {t : ℕ}
    {S : Matrix.Nonnegative m n R}
    (hfact : has_nonnegative_rank_factorization (S : Matrix m n R) t) :
    rank₊ S ≤ t := by
  change sInf {u : ℕ | has_nonnegative_rank_factorization (S : Matrix m n R) u} ≤ t
  simpa using
    (Nat.sInf_le hfact :
      sInf {u : ℕ | has_nonnegative_rank_factorization (S : Matrix m n R) u} ≤ t)

end ZeroLEOneClass

section PartialOrderSemiring

variable {m n R : Type*} [Semiring R] [PartialOrder R]

open Matrix
open scoped BigOperators Matrix NonnegativeRankNotation

/-- Over a semiring with a partial order, a matrix `S` has a size-`t` nonnegative factorization
if and only if it is a sum of `t` outer products whose two vector factors are each entrywise
nonnegative. -/
theorem has_nonnegative_rank_factorization_iff_exists_sum_vecMulVec
    {t : ℕ}
    {S : Matrix m n R} :
    has_nonnegative_rank_factorization S t ↔
      ∃ U : Fin t → m → R,
        ∃ V : Fin t → n → R,
          (∀ h i, 0 ≤ U h i) ∧
          (∀ h j, 0 ≤ V h j) ∧
          S = ∑ h, vecMulVec (U h) (V h) := by
  constructor
  · rintro hfact
    rcases (has_nonnegative_rank_factorization_iff).1 hfact with ⟨F, W, hF, hW, rfl⟩
    refine ⟨F.col, W.row, ?_, ?_, ?_⟩
    · intro h i
      simpa [Matrix.col_apply] using hF i h
    · intro h j
      simpa [Matrix.row_apply] using hW h j
    · ext i j
      have hsum :
          (∑ h, vecMulVec (F.col h) (W.row h)) i j = ∑ h, F i h * W h j := by
        simpa [Matrix.vecMulVec, Matrix.col_apply, Matrix.row_apply] using
          (Matrix.sum_apply i j Finset.univ (fun h ↦ vecMulVec (F.col h) (W.row h)))
      rw [Matrix.mul_apply, hsum]
  · rintro ⟨U, V, hU, hV, hS⟩
    refine (has_nonnegative_rank_factorization_iff).2
      ⟨Matrix.of (fun i h ↦ U h i), Matrix.of (fun h j ↦ V h j), ?_, ?_, ?_⟩
    · intro i h
      exact hU h i
    · intro h j
      exact hV h j
    · rw [hS]
      ext i j
      have hsum :
          (∑ h, vecMulVec (U h) (V h)) i j = ∑ h, U h i * V h j := by
        simpa [Matrix.vecMulVec] using
          (Matrix.sum_apply i j Finset.univ (fun h ↦ vecMulVec (U h) (V h)))
      simp only [hsum, Matrix.mul_apply, Matrix.of_apply]

section ZeroLEOneClass

variable [Finite n] [ZeroLEOneClass R]

/-- Over a semiring with a partial order and `0 ≤ 1`, the nonnegative rank of an entrywise
nonnegative matrix `S` with finite column index type is the least number of outer products
of pairs of entrywise nonnegative vectors whose sum is `S`. Zero outer products and the empty
sum are allowed. -/
theorem nonnegative_rank_isLeast_nonnegative_rank_one_sum_count
    (S : Matrix.Nonnegative m n R) :
    IsLeast
      {t : ℕ |
        ∃ U : Fin t → m → R,
          ∃ V : Fin t → n → R,
            (∀ h i, 0 ≤ U h i) ∧
            (∀ h j, 0 ≤ V h j) ∧
            S = ∑ h, vecMulVec (U h) (V h)}
      (rank₊ S) := by
  have hleast := nonnegative_rank_isLeast S
  refine ⟨?_, ?_⟩
  · exact (has_nonnegative_rank_factorization_iff_exists_sum_vecMulVec).1 hleast.1
  · intro t ht
    exact nonnegative_rank_le_of_has_nonnegative_rank_factorization
      ((has_nonnegative_rank_factorization_iff_exists_sum_vecMulVec).2 ht)

end ZeroLEOneClass
end PartialOrderSemiring

open Matrix
open scoped Matrix NonnegativeRankNotation

section LinearOrderedField

variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Nonnegative row and column scalings preserve entrywise nonnegativity, even after reindexing
rows and columns. -/
theorem Matrix.diagonal_mul_reindex_mul_diagonal_nonneg
    (S : Matrix m n R)
    (σ : Equiv.Perm m)
    (τ : Equiv.Perm n)
    (r : m → R)
    (c : n → R)
    (hS_nonneg : 0 ≤ S)
    (hr : ∀ i, 0 ≤ r i)
    (hc : ∀ j, 0 ≤ c j) :
    0 ≤ diagonal r * (S.reindex σ τ) * diagonal c := by
  intro i j
  -- Evaluate the transformed entry and multiply the three nonnegative factors.
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simpa [Matrix.reindex_apply, mul_assoc] using
    mul_nonneg (mul_nonneg (hr i) (hS_nonneg (σ.symm i) (τ.symm j))) (hc j)

/-- Positive row and column scalings preserve entrywise nonnegativity after row and column
reindexing. -/
theorem Matrix.diagonal_mul_reindex_mul_diagonal_nonneg_of_pos
    (S : Matrix m n R)
    (σ : Equiv.Perm m)
    (τ : Equiv.Perm n)
    (r : m → R)
    (c : n → R)
    (hS_nonneg : 0 ≤ S)
    (hr : ∀ i, 0 < r i)
    (hc : ∀ j, 0 < c j) :
    0 ≤ diagonal r * (S.reindex σ τ) * diagonal c :=
  Matrix.diagonal_mul_reindex_mul_diagonal_nonneg S σ τ r c hS_nonneg
    (fun i ↦ le_of_lt (hr i))
    (fun j ↦ le_of_lt (hc j))

/-- A nonnegative factorization transports across row/column reindexing and nonnegative diagonal
scalings. -/
theorem has_nonnegative_rank_factorization_scaling_reindex
    {t : ℕ}
    {S : Matrix m n R}
    (σ : Equiv.Perm m)
    (τ : Equiv.Perm n)
    (r : m → R)
    (c : n → R)
    (hr : ∀ i, 0 ≤ r i)
    (hc : ∀ j, 0 ≤ c j)
    (hfact : has_nonnegative_rank_factorization S t) :
    has_nonnegative_rank_factorization (diagonal r * (S.reindex σ τ) * diagonal c) t := by
  rcases (has_nonnegative_rank_factorization_iff).1 hfact with ⟨F, W, hF, hW, hmul⟩
  have hreindex_mul :
      (F.reindex σ (Equiv.refl _)) * (W.reindex (Equiv.refl _) τ) = S.reindex σ τ := by
    -- Reindexing the two factors separately is the same as reindexing their product.
    calc
      (F.reindex σ (Equiv.refl _)) * (W.reindex (Equiv.refl _) τ)
          = (F * W).reindex σ τ := by
              simpa [Matrix.reindex_apply] using
                (Matrix.submatrix_mul_equiv F W σ.symm (Equiv.refl (Fin t)) τ.symm)
      _ = S.reindex σ τ := by
        rw [← hmul]
  refine (has_nonnegative_rank_factorization_iff).2 ?_
  refine ⟨diagonal r * (F.reindex σ (Equiv.refl _)),
    (W.reindex (Equiv.refl _) τ) * diagonal c, ?_, ?_, ?_⟩
  · intro i j
    -- The left factor only scales reindexed rows, so nonnegativity is entrywise immediate.
    rw [Matrix.diagonal_mul]
    simpa [Matrix.reindex_apply] using mul_nonneg (hr i) (hF (σ.symm i) j)
  · intro i j
    -- The right factor only scales reindexed columns, so nonnegativity is also entrywise.
    rw [Matrix.mul_diagonal]
    simpa [Matrix.reindex_apply] using mul_nonneg (hW i (τ.symm j)) (hc j)
  · -- Normalize the transported product back to the target scaled-and-reindexed matrix.
    calc
      diagonal r * (S.reindex σ τ) * diagonal c
          = diagonal r * ((F.reindex σ (Equiv.refl _)) * (W.reindex (Equiv.refl _) τ)) *
              diagonal c := by
              rw [hreindex_mul]
      _ = (diagonal r * (F.reindex σ (Equiv.refl _))) *
            ((W.reindex (Equiv.refl _) τ) * diagonal c) := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc]

omit [IsStrictOrderedRing R] in
/-- After reindexing back, reciprocal diagonal scalings recover the original matrix. The inverse
scales at row `i` and column `j` are `(r (σ i))⁻¹` and `(c (τ j))⁻¹`, respectively. -/
lemma Matrix.diagonal_mul_reindex_mul_diagonal_cancel
    (S : Matrix m n R)
    (σ : Equiv.Perm m)
    (τ : Equiv.Perm n)
    (r : m → R)
    (c : n → R)
    (hr : ∀ i, 0 < r i)
    (hc : ∀ j, 0 < c j) :
    diagonal (fun i ↦ (r (σ i))⁻¹) *
        ((diagonal r * (S.reindex σ τ) * diagonal c).reindex σ.symm τ.symm) *
        diagonal (fun j ↦ (c (τ j))⁻¹) =
      S := by
  ext i j
  have hr_ne : r (σ i) ≠ 0 := ne_of_gt (hr (σ i))
  have hc_ne : c (τ j) ≠ 0 := ne_of_gt (hc (τ j))
  -- Evaluate the entry after reindexing back, so the inverse scalings cancel explicitly.
  simp [Matrix.reindex_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hr_ne, hc_ne, mul_assoc]

/-- Positive row and column scalings together with row/column reindexing preserve nonnegative
rank. -/
theorem nonnegative_rank_eq_of_scaling_reindex
    (S : Matrix.Nonnegative m n R)
    (σ : Equiv.Perm m)
    (τ : Equiv.Perm n)
    (r : m → R)
    (c : n → R)
    (hr : ∀ i, 0 < r i)
    (hc : ∀ j, 0 < c j) :
    rank₊
      ⟨diagonal r * ((S : Matrix m n R).reindex σ τ) * diagonal c,
        Matrix.diagonal_mul_reindex_mul_diagonal_nonneg_of_pos (S : Matrix m n R) σ τ r c S.2 hr hc⟩ =
      rank₊ S := by
  let T : Matrix.Nonnegative m n R :=
    ⟨diagonal r * ((S : Matrix m n R).reindex σ τ) * diagonal c,
      Matrix.diagonal_mul_reindex_mul_diagonal_nonneg_of_pos (S : Matrix m n R) σ τ r c S.2 hr hc⟩
  let rinv : m → R := fun i ↦ (r (σ i))⁻¹
  let cinv : n → R := fun j ↦ (c (τ j))⁻¹
  have hforward :
      rank₊ T ≤ rank₊ S := by
    have hleast := nonnegative_rank_isLeast S
    -- Transport a minimal factorization of `S` to a factorization of the transformed matrix.
    exact nonnegative_rank_le_of_has_nonnegative_rank_factorization
      (has_nonnegative_rank_factorization_scaling_reindex σ τ r c
        (fun i ↦ le_of_lt (hr i))
        (fun j ↦ le_of_lt (hc j))
        hleast.1)
  have hreverse :
      rank₊ S ≤ rank₊ T := by
    have hleast := nonnegative_rank_isLeast T
    have hback :
        has_nonnegative_rank_factorization
          (diagonal rinv * ((T : Matrix m n R).reindex σ.symm τ.symm) * diagonal cinv)
          (rank₊ T) := by
      -- Apply the same transport lemma to the inverse permutations and reciprocal scalings.
      exact has_nonnegative_rank_factorization_scaling_reindex σ.symm τ.symm rinv cinv
        (fun i ↦ le_of_lt (inv_pos.mpr (hr (σ i))))
        (fun j ↦ le_of_lt (inv_pos.mpr (hc (τ j))))
        hleast.1
    have hback_eq :
        has_nonnegative_rank_factorization (S : Matrix m n R)
          (rank₊ T) := by
      have hundo :
          diagonal rinv * ((T : Matrix m n R).reindex σ.symm τ.symm) * diagonal cinv =
            (S : Matrix m n R) := by
        -- The inverse transport really reconstructs the original matrix.
        simpa [T, rinv, cinv, Matrix.reindex_apply] using
          (Matrix.diagonal_mul_reindex_mul_diagonal_cancel (S : Matrix m n R) σ τ r c hr hc)
      rw [hundo] at hback
      exact hback
    exact nonnegative_rank_le_of_has_nonnegative_rank_factorization hback_eq
  -- The two transported minimal factorizations give both inequalities.
  simpa [T] using le_antisymm hforward hreverse

end LinearOrderedField

end
