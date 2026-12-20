/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/
module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Order.Fin.Tuple

/-!
# Leading principal minors

These determinant identities relate a principal block containing the head to
the corresponding restriction of the head Schur complement. For matrices
indexed by `Fin`, they give a recurrence for consecutive leading principal minors.
-/

@[expose] public section

namespace Fin

/-- The canonical head-tail equivalence for `Fin (n + 1)`, splitting off `0`. -/
noncomputable def headTailEquiv (n : Nat) :
    Fin (n + 1) ≃ Unit ⊕ Fin n :=
  (Equiv.sumCompl (fun i : Fin (n + 1) => i = 0)).symm.trans
    (Equiv.sumCongr
      ({ toFun := fun _ => (),
         invFun := fun _ => ⟨0, rfl⟩,
         left_inv := by
           intro x
           rcases x with ⟨x, hx⟩
           subst hx
           rfl,
         right_inv := by
           intro u
           cases u
           rfl } : { i : Fin (n + 1) // i = 0 } ≃ Unit)
      ((finSuccAboveOrderIso (0 : Fin (n + 1))).symm.toEquiv))

/-- The inverse head-tail equivalence sends the head to zero. -/
@[simp] lemma headTailEquiv_symm_inl (n : Nat) :
    (headTailEquiv n).symm (Sum.inl ()) = (0 : Fin (n + 1)) := by
  rfl

/-- The inverse head-tail equivalence sends a tail index to its successor. -/
@[simp] lemma headTailEquiv_symm_inr (n : Nat) (i : Fin n) :
    (headTailEquiv n).symm (Sum.inr i) = Fin.succ i := by
  rfl

/-- The head-tail equivalence sends zero to the head. -/
@[simp] lemma headTailEquiv_apply_zero (n : Nat) :
    headTailEquiv n (0 : Fin (n + 1)) = Sum.inl () := by
  apply (headTailEquiv n).symm.injective
  simp

/-- The head-tail equivalence sends a successor to the corresponding tail index. -/
@[simp] lemma headTailEquiv_apply_succ (n : Nat) (i : Fin n) :
    headTailEquiv n (Fin.succ i) = Sum.inr i := by
  apply (headTailEquiv n).symm.injective
  simp

/-- Transporting an initial-interval index back to `Fin k` and including it into
`Fin n` recovers the original index. -/
@[simp] lemma castLE_castLEOrderIso_symm
    {n k : Nat} (hk : k ≤ n)
    (i : { i : Fin n // (i : Nat) < k }) :
    Fin.castLE hk ((Fin.castLEOrderIso hk).symm i) = (i : Fin n) := by
  apply Fin.ext
  simp [Fin.castLEOrderIso]

end Fin

namespace Matrix

variable {R : Type*}

section LeadingPrincipalBlocks

variable {τ : Type*}
variable [Field R] [Fintype τ] [DecidableEq τ]

/-- The Schur complement of the head block in a `Unit ⊕ τ` head-tail matrix. -/
noncomputable def headTailSchurComplement
    (A : Matrix (Unit ⊕ τ) (Unit ⊕ τ) R)
    [Invertible A.toBlocks₁₁] :
    Matrix τ τ R :=
  A.toBlocks₂₂ - A.toBlocks₂₁ * ⅟(A.toBlocks₁₁) * A.toBlocks₁₂

/--
The principal block containing the head and the tail indices satisfying `p`,
written in head-tail coordinates.
-/
noncomputable def headTailPrincipalBlock
    (A : Matrix (Unit ⊕ τ) (Unit ⊕ τ) R)
    (p : τ → Prop) [DecidablePred p] :
    Matrix (Unit ⊕ { i : τ // p i }) (Unit ⊕ { i : τ // p i }) R :=
  Matrix.fromBlocks
    A.toBlocks₁₁
    (A.toBlocks₁₂.submatrix id Subtype.val)
    (A.toBlocks₂₁.submatrix Subtype.val id)
    (A.toBlocks₂₂.submatrix Subtype.val Subtype.val)

/-- The `p`-tail principal block of the head Schur complement. -/
noncomputable def schurPrincipalBlock
    (A : Matrix (Unit ⊕ τ) (Unit ⊕ τ) R)
    (p : τ → Prop) [DecidablePred p]
    [Invertible A.toBlocks₁₁] :
    Matrix { i : τ // p i } { i : τ // p i } R :=
  (headTailSchurComplement A).submatrix Subtype.val Subtype.val

/-- Taking the Schur complement of the retained head commutes with restricting the tail to `p`. -/
lemma headTailPrincipalBlock_schur_eq
    (A : Matrix (Unit ⊕ τ) (Unit ⊕ τ) R)
    (p : τ → Prop) [DecidablePred p]
    [Invertible A.toBlocks₁₁] :
    (A.toBlocks₂₂.submatrix Subtype.val Subtype.val -
        A.toBlocks₂₁.submatrix Subtype.val id *
          ⅟(A.toBlocks₁₁) *
          A.toBlocks₁₂.submatrix id Subtype.val) =
      schurPrincipalBlock A p := by
  ext i j
  simp [schurPrincipalBlock, headTailSchurComplement, Matrix.mul_apply]

/--
Schur-complement determinant product formula for a head-containing principal
block.  Taking `p` to be the first `k` tail indices gives the usual relation
between consecutive leading principal minors:

`det Δ(head ∪ p) = det A₁₁ * det Δ_p(Schur(A))`.
-/
theorem det_headTailPrincipalBlock_eq_det_mul_schurPrincipalBlock
    (A : Matrix (Unit ⊕ τ) (Unit ⊕ τ) R)
    (p : τ → Prop) [DecidablePred p]
    [Invertible A.toBlocks₁₁] :
    (headTailPrincipalBlock A p).det =
      A.toBlocks₁₁.det * (schurPrincipalBlock A p).det := by
  rw [headTailPrincipalBlock]
  rw [Matrix.det_fromBlocks₁₁]
  rw [headTailPrincipalBlock_schur_eq (A := A) (p := p)]

end LeadingPrincipalBlocks

section FinLeadingPrincipalMinors

variable [Field R]

/-- The leading `k × k` principal block of a `Fin n` indexed matrix. -/
noncomputable def leadingPrincipalBlock
    {n : Nat} (A : Matrix (Fin n) (Fin n) R)
    (k : Nat) (hk : k ≤ n) :
    Matrix (Fin k) (Fin k) R :=
  A.submatrix (Fin.castLE hk) (Fin.castLE hk)

/-- The leading principal minor of order `k`. -/
noncomputable def leadingPrincipalMinor
    {n : Nat} (A : Matrix (Fin n) (Fin n) R)
    (k : Nat) (hk : k ≤ n) : R :=
  (leadingPrincipalBlock A k hk).det

/--
The leading `(k + 1) × (k + 1)` block of a `Fin (n + 1)` matrix is the same,
up to reindexing, as the head-containing head-tail principal block formed from
the first `k` tail indices.
-/
theorem det_leadingPrincipalBlock_succ_eq_headTailPrincipalBlock
    {n k : Nat}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hk : k ≤ n) :
    (leadingPrincipalBlock A (k + 1) (Nat.succ_le_succ hk)).det =
      (headTailPrincipalBlock
        (Matrix.reindex (Fin.headTailEquiv n) (Fin.headTailEquiv n) A)
        (fun i : Fin n => (i : Nat) < k)).det := by
  let eSmall : Fin (k + 1) ≃ Unit ⊕ { i : Fin n // (i : Nat) < k } :=
    (Fin.headTailEquiv k).trans
      (Equiv.sumCongr (Equiv.refl Unit)
        ((Fin.castLEOrderIso hk).toEquiv))
  rw [show (leadingPrincipalBlock A (k + 1) (Nat.succ_le_succ hk)).det =
      (Matrix.reindex eSmall eSmall
        (leadingPrincipalBlock A (k + 1) (Nat.succ_le_succ hk))).det by
        rw [Matrix.det_reindex_self]]
  congr 1
  ext i j
  cases i with
  | inl u =>
      cases u
      cases j with
      | inl v =>
          cases v
          simp [leadingPrincipalBlock, headTailPrincipalBlock, eSmall,
            Matrix.toBlocks₁₁, Matrix.reindex_apply]
      | inr jj =>
          simp [leadingPrincipalBlock, headTailPrincipalBlock, eSmall,
            Matrix.toBlocks₁₂, Matrix.reindex_apply]
  | inr ii =>
      cases j with
      | inl v =>
          cases v
          simp [leadingPrincipalBlock, headTailPrincipalBlock, eSmall,
            Matrix.toBlocks₂₁, Matrix.reindex_apply]
      | inr jj =>
          simp [leadingPrincipalBlock, headTailPrincipalBlock, eSmall,
            Matrix.toBlocks₂₂, Matrix.reindex_apply]

/-- Restricting the Schur complement to the first `k` tail indices gives a block
whose determinant is the leading principal minor of order `k`. -/
lemma det_schurPrincipalBlock_eq_leadingPrincipalMinor
    {n k : Nat}
    (A : Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) R)
    (hk : k ≤ n)
    [Invertible A.toBlocks₁₁] :
    (schurPrincipalBlock A (fun i : Fin n => (i : Nat) < k)).det =
      leadingPrincipalMinor (headTailSchurComplement A) k hk := by
  rw [leadingPrincipalMinor, leadingPrincipalBlock, schurPrincipalBlock]
  rw [show
      (headTailSchurComplement A).submatrix Subtype.val Subtype.val =
        Matrix.reindex ((Fin.castLEOrderIso hk).toEquiv)
          ((Fin.castLEOrderIso hk).toEquiv)
          ((headTailSchurComplement A).submatrix
            (Fin.castLE hk) (Fin.castLE hk)) by
    ext i j
    simp [Matrix.reindex_apply]]
  rw [Matrix.det_reindex_self]

/--
Schur-complement determinant product formula for consecutive leading principal
minors of a `Fin (n + 1)` indexed matrix.  After splitting off index `0`, the
leading `(k + 1)` minor is the head pivot determinant times the leading `k`
minor of the Schur complement.
-/
theorem leadingPrincipalMinor_succ_eq_head_det_mul_schur
    {n k : Nat}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hk : k ≤ n)
    [Invertible
      (Matrix.reindex (Fin.headTailEquiv n) (Fin.headTailEquiv n) A).toBlocks₁₁] :
    leadingPrincipalMinor A (k + 1) (Nat.succ_le_succ hk) =
      (Matrix.reindex (Fin.headTailEquiv n) (Fin.headTailEquiv n) A).toBlocks₁₁.det *
        leadingPrincipalMinor
          (headTailSchurComplement
            (Matrix.reindex (Fin.headTailEquiv n) (Fin.headTailEquiv n) A))
          k hk := by
  rw [leadingPrincipalMinor]
  rw [det_leadingPrincipalBlock_succ_eq_headTailPrincipalBlock (A := A) hk]
  rw [det_headTailPrincipalBlock_eq_det_mul_schurPrincipalBlock]
  congr 1
  rw [det_schurPrincipalBlock_eq_leadingPrincipalMinor]

/-- All proper nonzero-order leading principal minors of a `Fin n` matrix are nonzero. -/
noncomputable def HasNonzeroProperLeadingPrincipalMinors
    {n : Nat} (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ k, 0 < k → ∀ hk : k < n, leadingPrincipalMinor A k (Nat.le_of_lt hk) ≠ 0

/-- The order-one leading principal minor is the determinant of the head block
after splitting off zero. -/
lemma leadingPrincipalMinor_one_eq_head_det
    {n : Nat}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    leadingPrincipalMinor A 1 (Nat.succ_le_succ (Nat.zero_le n)) =
      (Matrix.reindex (Fin.headTailEquiv n) (Fin.headTailEquiv n) A).toBlocks₁₁.det := by
  rw [leadingPrincipalMinor]
  rw [Matrix.det_eq_elem_of_subsingleton _ (0 : Fin 1)]
  rw [Matrix.det_eq_elem_of_subsingleton _ ()]
  simp [leadingPrincipalBlock, Matrix.toBlocks₁₁, Matrix.reindex_apply]

/-- In dimension at least two, nonzero proper leading principal minors imply
that the determinant of the head block is nonzero. -/
lemma head_det_ne_zero_of_nonzeroProperLeadingPrincipalMinors
    {n : Nat}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hA : HasNonzeroProperLeadingPrincipalMinors A)
    (hn : 0 < n) :
    (Matrix.reindex (Fin.headTailEquiv n) (Fin.headTailEquiv n) A).toBlocks₁₁.det ≠ 0 := by
  rw [← leadingPrincipalMinor_one_eq_head_det A]
  exact hA 1 Nat.succ_pos' (Nat.succ_lt_succ hn)

/-- If the leading block is invertible, the head-tail Schur complement inherits
nonzero proper leading principal minors from the original matrix. -/
lemma schur_nonzeroProperLeadingPrincipalMinors
    {n : Nat}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hA : HasNonzeroProperLeadingPrincipalMinors A)
    [Invertible
      (Matrix.reindex (Fin.headTailEquiv n) (Fin.headTailEquiv n) A).toBlocks₁₁] :
    HasNonzeroProperLeadingPrincipalMinors
      (headTailSchurComplement
        (Matrix.reindex (Fin.headTailEquiv n) (Fin.headTailEquiv n) A)) := by
  intro k _hkpos hk
  have hk_le : k ≤ n := Nat.le_of_lt hk
  have hprod := leadingPrincipalMinor_succ_eq_head_det_mul_schur
    (A := A) (k := k) (hk := hk_le)
  have hsucc_ne :
      leadingPrincipalMinor A (k + 1) (Nat.succ_le_succ hk_le) ≠ 0 :=
    hA (k + 1) (Nat.succ_pos k) (Nat.succ_lt_succ hk)
  intro hzero
  apply hsucc_ne
  rw [hprod, hzero, mul_zero]

end FinLeadingPrincipalMinors

end Matrix
