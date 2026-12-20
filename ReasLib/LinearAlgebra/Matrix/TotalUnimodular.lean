/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular

/-!
# Total unimodularity and matrix operations

This module proves that flipping selected row signs, duplicating rows, and
adjoining negated rows or columns preserve total unimodularity. It also
characterizes total unimodularity by the full-row minors of the matrix augmented
with identity columns. For integer matrices, total unimodularity forces every
entry to be `0`, `1`, or `-1`.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Sections 4.2 and 4.12.
-/

@[expose] public section

namespace Matrix

section FlipRowSigns

variable {m n R : Type*} [Neg R]

/-- `flipRowSigns A s` is obtained from `A` by multiplying each row with `s i = true` by `-1` and
leaving the remaining rows unchanged. -/
def flipRowSigns (A : Matrix m n R) (s : m → Bool) : Matrix m n R :=
  fun i j ↦ if s i then -A i j else A i j

end FlipRowSigns


section Exercise45

variable {m n : ℕ} {R : Type*} [CommRing R]

/-- multiplying any chosen set of rows by `-1` changes each square minor
only by an overall sign, so total unimodularity is preserved. -/
theorem IsTotallyUnimodular.flipRowSigns
    {α β : Type*} {A : Matrix α β R} (hA : A.IsTotallyUnimodular) (s : α → Bool) :
    (A.flipRowSigns s).IsTotallyUnimodular := by
  -- Rewrite each minor as a diagonal row-scaling of the corresponding minor of `A`.
  rw [Matrix.isTotallyUnimodular_iff] at hA ⊢
  intro k f g
  let ε : Fin k → R := fun i ↦ if s (f i) then (-1 : R) else 1
  have hsub :
      (A.flipRowSigns s).submatrix f g = Matrix.diagonal ε * A.submatrix f g := by
    ext i j
    simp [ε, Matrix.flipRowSigns, Matrix.diagonal_mul]
  have hdet :
      (Matrix.diagonal ε * A.submatrix f g).det =
        (∏ i, ε i) * (A.submatrix f g).det := by
    conv_lhs => simp [Matrix.diagonal_mul]
  rw [hsub, hdet]
  let τ : Fin k → SignType := fun i ↦ if s (f i) then (-1 : SignType) else 1
  have hprod : (∏ i, ε i) ∈ Set.range SignType.cast := by
    have hcast : ((↑(∏ i, τ i) : R)) = ∏ i, ↑(τ i) := by
      classical
      let u : Finset (Fin k) := Finset.univ
      change ((↑(Finset.prod u τ) : R)) = Finset.prod u fun i ↦ ↑(τ i)
      clear_value u
      induction u using Finset.induction_on with
      | empty =>
          simp
      | @insert a s ha ih =>
          simp [ha, ih, SignType.coe_mul]
    have hετ : ∀ i, ε i = ((τ i : SignType) : R) := by
      intro i
      by_cases hsfi : s (f i)
      · simp [ε, τ, hsfi]
      · simp [ε, τ, hsfi]
    refine ⟨∏ i, τ i, ?_⟩
    calc
      ((↑(∏ i, τ i) : R)) = ∏ i, ↑(τ i) := hcast
      _ = ∏ i, ε i := by simp_rw [hετ]
  -- The determinant of the scaled minor is the product of two sign values.
  change ((∏ i, ε i) * (A.submatrix f g).det) ∈ MonoidHom.mrange SignType.castHom.toMonoidHom
  exact mul_mem (by simpa using hprod) (by simpa using hA k f g)

/-- an injective `k × k` minor of `A` can be padded with identity columns
to become a full-row `m × m` minor of `(A | I)`. -/
theorem padded_minor_det_fromCols_one
    (A : Matrix (Fin m) (Fin n) R)
    {k : ℕ} (f : Fin k → Fin m) (g : Fin k → Fin n)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ cols : Fin m ↪ (Fin n ⊕ Fin m),
      ((Matrix.fromCols A (1 : Matrix (Fin m) (Fin m) R)).submatrix id cols).det =
        (A.submatrix f g).det := by
  classical
  let ef : Fin k ↪ Fin m := ⟨f, hf⟩
  let eg : Fin k ↪ Fin n := ⟨g, hg⟩
  let eRange : Fin k ≃ Set.range f := ef.toEquivRange
  let leftCols' : Set.range f ↪ Fin n :=
    ⟨eg ∘ eRange.symm, eg.injective.comp eRange.symm.injective⟩
  let rightCols' : {i : Fin m // i ∉ Set.range f} ↪ Fin m :=
    Function.Embedding.subtype fun i : Fin m ↦ i ∉ Set.range f
  let splitFun : Set.range f ⊕ {i : Fin m // i ∉ Set.range f} → Fin n ⊕ Fin m :=
    Sum.elim (Sum.inl ∘ leftCols') (Sum.inr ∘ rightCols')
  have hsplitFun : Function.Injective splitFun := by
    intro x y hxy
    cases x <;> cases y
    · exact congrArg Sum.inl (leftCols'.injective (Sum.inl.inj hxy))
    · cases hxy
    · cases hxy
    · exact congrArg Sum.inr (rightCols'.injective (Sum.inr.inj hxy))
  let splitCols : Set.range f ⊕ {i : Fin m // i ∉ Set.range f} ↪ Fin n ⊕ Fin m :=
    ⟨splitFun, hsplitFun⟩
  let eCompl : Fin m ≃ Set.range f ⊕ {i : Fin m // i ∉ Set.range f} :=
    (Equiv.sumCompl fun i : Fin m ↦ i ∈ Set.range f).symm
  let cols : Fin m ↪ Fin n ⊕ Fin m :=
    ⟨splitCols ∘ eCompl, splitCols.injective.comp eCompl.injective⟩
  let B : Matrix (Fin m) (Fin m) R :=
    (Matrix.fromCols A (1 : Matrix (Fin m) (Fin m) R)).submatrix id cols
  let topLeft : Matrix (Set.range f) (Set.range f) R :=
    A.submatrix Subtype.val leftCols'
  let bottomLeft : Matrix {i : Fin m // i ∉ Set.range f} (Set.range f) R :=
    A.submatrix Subtype.val leftCols'
  let blockMatrix :
      Matrix (Set.range f ⊕ {i : Fin m // i ∉ Set.range f})
        (Set.range f ⊕ {i : Fin m // i ∉ Set.range f}) R :=
    Matrix.fromBlocks topLeft
      (0 : Matrix (Set.range f) {i : Fin m // i ∉ Set.range f} R)
      bottomLeft
      (1 : Matrix {i : Fin m // i ∉ Set.range f} {i : Fin m // i ∉ Set.range f} R)
  have hblock :
      B.reindex eCompl eCompl = blockMatrix := by
    -- After reordering rows and columns into chosen rows versus complementary rows, the padded
    -- minor becomes lower block triangular with identity on the complementary block.
    ext i j; cases i <;> cases j
    · simp [B, cols, eCompl, splitCols, splitFun, topLeft, blockMatrix, leftCols', rightCols']
    · rename_i i j
      have hij : (i : Fin m) ≠ j := by
        intro h
        exact j.2 (h ▸ i.2)
      simp [B, cols, eCompl, splitCols, splitFun, topLeft, blockMatrix, leftCols', rightCols',
        hij]
    · simp [B, cols, eCompl, splitCols, splitFun, bottomLeft, blockMatrix, leftCols', rightCols']
    · rename_i i j
      by_cases hij : i = j
      · subst hij
        simp [B, cols, eCompl, splitCols, splitFun, blockMatrix, leftCols', rightCols']
      · have hne : (i : Fin m) ≠ j := by
          intro h
          exact hij (Subtype.ext h)
        simp [B, cols, eCompl, splitCols, splitFun, blockMatrix, leftCols', rightCols', hij, hne]
  have htop :
      topLeft = (A.submatrix f g).reindex eRange eRange := by
    -- The top-left block is exactly the chosen `k × k` minor, reindexed by the range equivalence.
    ext i j
    change A i.1 (leftCols' j) = A (f (eRange.symm i)) (g (eRange.symm j))
    rw [show f (eRange.symm i) = i.1 by
      exact congrArg Subtype.val (eRange.apply_symm_apply i)]
    rfl
  refine ⟨cols, ?_⟩
  -- Determinants are unchanged by the reindexing, and the lower triangular block has determinant
  -- equal to the determinant of its top-left block.
  calc
    B.det = (B.reindex eCompl eCompl).det := by
      symm
      exact Matrix.det_reindex_self eCompl B
    _ = blockMatrix.det := by rw [hblock]
    _ = topLeft.det := by rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    _ = ((A.submatrix f g).reindex eRange eRange).det := by rw [htop]
    _ = (A.submatrix f g).det := by rw [Matrix.det_reindex_self eRange]

/-- if every full-row minor of `(A | I)` has determinant `0`, `1`, or
`-1`, then every square minor of `A` does as well. -/
theorem isTotallyUnimodular_of_fromColsOne
    (A : Matrix (Fin m) (Fin n) R)
    (hA : ∀ cols : Fin m ↪ Fin n ⊕ Fin m,
      ((Matrix.fromCols A (1 : Matrix (Fin m) (Fin m) R)).submatrix id cols).det ∈
        Set.range SignType.cast) :
    A.IsTotallyUnimodular := by
  -- Reduce total unimodularity to the arbitrary-minor formulation and only use padding when the
  -- selected rows and columns are injective.
  rw [Matrix.isTotallyUnimodular_iff]
  intro k f g
  by_cases hfg : Function.Injective f ∧ Function.Injective g
  · obtain ⟨cols, hcols⟩ := Matrix.padded_minor_det_fromCols_one A f g hfg.1 hfg.2
    simpa [hcols] using hA cols
  · use 0
    simp_rw [not_and_or, Function.not_injective_iff] at hfg
    obtain ⟨i, j, hfij, hij⟩ | ⟨i, j, hgij, hij⟩ := hfg
    · rw [← Matrix.det_transpose, Matrix.transpose_submatrix]
      symm
      apply Matrix.det_zero_of_column_eq hij.symm
      simp [hfij]
    · symm
      apply Matrix.det_zero_of_column_eq hij
      simp [hgij]


/-- Total unimodularity is preserved by adjoining the negated copy of a matrix as a second column block. -/
theorem isTotallyUnimodular_fromCols_neg_iff
    (A : Matrix (Fin m) (Fin n) R) :
    A.IsTotallyUnimodular ↔ (Matrix.fromCols A (-A)).IsTotallyUnimodular := by
  constructor
  · intro hA
    have hDup : (Matrix.fromCols A A).IsTotallyUnimodular := by
      have hsub : Matrix.fromCols A A = A.submatrix id (Sum.elim id id) := by
        ext i j
        cases j <;> rfl
      simpa [hsub] using hA.submatrix id (Sum.elim id id)
    have hRows : (Matrix.fromRows A.transpose A.transpose).IsTotallyUnimodular := by
      -- Move the duplicated-column statement to the transpose, where sign changes act on rows.
      simpa [Matrix.transpose_fromCols] using hDup.transpose
    let s : Fin n ⊕ Fin n → Bool := Sum.elim (fun _ : Fin n ↦ false) (fun _ : Fin n ↦ true)
    have hFlip :
        ((Matrix.fromRows A.transpose A.transpose).flipRowSigns s).IsTotallyUnimodular :=
      hRows.flipRowSigns s
    have hEq :
        (Matrix.fromRows A.transpose A.transpose).flipRowSigns s =
          Matrix.fromRows A.transpose (-A.transpose) := by
      -- Flipping exactly the second block of rows negates the second block.
      ext i j; cases i <;> simp [s, Matrix.flipRowSigns]
    have hNegRows : (Matrix.fromRows A.transpose (-A.transpose)).IsTotallyUnimodular := by
      simpa [hEq] using hFlip
    -- Transposing back turns the row statement into the desired column statement.
    simpa [Matrix.transpose_fromRows] using hNegRows.transpose
  · intro hA
    -- Recover `A` as the left block submatrix of `(A | -A)`.
    have hleft : (Matrix.fromCols A (-A)).submatrix id Sum.inl = A := by
      ext i j
      rfl
    simpa [hleft] using hA.submatrix id Sum.inl

/-- Total unimodularity is equivalent to the determinant-sign condition on all full-row minors of the identity augmentation. -/
theorem isTotallyUnimodular_fromCols_one_det_iff
    (A : Matrix (Fin m) (Fin n) R) :
    A.IsTotallyUnimodular ↔
      ∀ cols : Fin m ↪ Fin n ⊕ Fin m,
        ((Matrix.fromCols A (1 : Matrix (Fin m) (Fin m) R)).submatrix id cols).det ∈
          Set.range SignType.cast := by
  constructor
  · intro hA
    have hAI :
        (Matrix.fromCols A (1 : Matrix (Fin m) (Fin m) R)).IsTotallyUnimodular :=
      hA.fromCols_one
    rw [Matrix.isTotallyUnimodular_iff] at hAI
    -- Full-row minors are a special case of the arbitrary square minors controlled by total
    -- unimodularity.
    intro cols
    simpa using hAI m id cols
  · intro hA
    -- Pad each injective square minor of `A` with identity columns to reduce to the Chapter 1
    -- unimodularity hypothesis on `(A | I)`.
    exact Matrix.isTotallyUnimodular_of_fromColsOne A hA

/-- Total unimodularity is equivalent to total unimodularity after every row-wise sign flip. -/
theorem isTotallyUnimodular_flipRowSigns_iff
    (A : Matrix (Fin m) (Fin n) R) :
    A.IsTotallyUnimodular ↔
      ∀ s : Fin m → Bool, (A.flipRowSigns s).IsTotallyUnimodular := by
  constructor
  · intro hA s
    -- Row sign changes preserve total unimodularity.
    exact hA.flipRowSigns s
  · intro hA
    -- Choosing the trivial sign pattern recovers the original matrix.
    have htrivial : A.flipRowSigns (fun _ ↦ false) = A := by
      ext i j
      simp [Matrix.flipRowSigns]
    simpa [htrivial] using hA (fun _ ↦ false)


end Exercise45

section RowBlocks

variable {ι κ R : Type*} [CommRing R]

/-- Stacking two copies of a matrix preserves and reflects total unimodularity. -/
theorem fromRows_self_isTotallyUnimodular_iff
    (A : Matrix ι κ R) :
    (Matrix.fromRows A A).IsTotallyUnimodular ↔ A.IsTotallyUnimodular := by
  constructor
  · intro hAA
    exact hAA.submatrix Sum.inl id
  · intro hA
    -- `fromRows A A` is just a row-submatrix of `A` with repeated rows allowed.
    have hdup : Matrix.fromRows A A = A.submatrix (Sum.elim id id) id := by
      ext i j
      cases i <;> simp
    simpa [hdup] using hA.submatrix (Sum.elim id id) (id)

/-- The sign attached to a duplicated row block records whether that row
comes from `A` or from `-A`. -/
private def duplicated_row_sign : ι ⊕ ι → SignType :=
  Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)

/-- Every square submatrix of `fromRows A (-A)` is obtained from the
corresponding square submatrix of `fromRows A A` by multiplying rows by signs. -/
private theorem fromRows_self_neg_submatrix_eq_diagonal
    (A : Matrix ι κ R) {k : Type*} [Fintype k] [DecidableEq k]
    (f : k → ι ⊕ ι) (g : k → κ) :
    (Matrix.fromRows A (-A)).submatrix f g =
      Matrix.diagonal (fun i ↦ (duplicated_row_sign (f i) : R)) *
        (Matrix.fromRows A A).submatrix f g := by
  -- Each selected row is either unchanged or multiplied by `-1`.
  ext i j
  cases hfi : f i with
  | inl r =>
      simp [Matrix.diagonal_mul, duplicated_row_sign, hfi]
  | inr r =>
      simp [Matrix.diagonal_mul, duplicated_row_sign, hfi]

/-- Stacking a matrix `A` above `-A` preserves and reflects total unimodularity. -/
theorem fromRows_self_neg_isTotallyUnimodular_iff
    (A : Matrix ι κ R) :
    (Matrix.fromRows A (-A)).IsTotallyUnimodular ↔ A.IsTotallyUnimodular := by
  constructor
  · intro hA
    exact hA.submatrix Sum.inl id
  · intro hA
    have hDup : (Matrix.fromRows A A).IsTotallyUnimodular :=
      (fromRows_self_isTotallyUnimodular_iff A).2 hA
    rw [Matrix.isTotallyUnimodular_iff] at hDup ⊢
    intro k f g
    -- Compare the chosen minor to the duplicated-row minor by a diagonal sign matrix.
    have hsign :
        (Matrix.diagonal (fun i ↦ (duplicated_row_sign (f i) : R))).det ∈
          Set.range SignType.cast := by
      refine ⟨∏ i, duplicated_row_sign (f i), ?_⟩
      have hcast :
          ((↑(∏ i, duplicated_row_sign (f i)) : R)) =
            ∏ i, ↑(duplicated_row_sign (f i)) := by
        classical
        let u : Finset (Fin k) := Finset.univ
        change ((↑(Finset.prod u (fun i ↦ duplicated_row_sign (f i))) : R)) =
          Finset.prod u fun i ↦ ↑(duplicated_row_sign (f i))
        clear_value u
        induction u using Finset.induction_on with
        | empty =>
            simp
        | insert a s ha ih =>
            simp [ha, ih, SignType.coe_mul]
      simpa [Matrix.det_diagonal] using hcast
    rcases hsign with ⟨s₁, hs₁⟩
    rcases hDup k f g with ⟨s₂, hs₂⟩
    rw [fromRows_self_neg_submatrix_eq_diagonal, Matrix.det_mul]
    refine ⟨s₁ * s₂, ?_⟩
    simp [hs₁, hs₂, SignType.coe_mul]

end RowBlocks

end Matrix

section ZeroOneNegOneEntries

variable {m n : Type*}

/-- An integer matrix has only `0`, `1`, and `-1` entries when every entry lies in the
canonical image of `SignType.cast`. -/
def HasZeroOneNegOneEntries (A : Matrix m n ℤ) : Prop :=
  ∀ i j, A i j ∈ Set.range (SignType.cast : SignType → ℤ)

/-- The range formulation of `HasZeroOneNegOneEntries` is equivalent to its entrywise
`0`, `1`, or `-1` characterization. -/
theorem hasZeroOneNegOneEntries_iff (A : Matrix m n ℤ) :
    HasZeroOneNegOneEntries A ↔
      ∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1 := by
  constructor
  · intro hA i j
    rcases hA i j with ⟨s, hs⟩
    cases s with
    | zero => exact Or.inl <| by simpa using hs.symm
    | neg => exact Or.inr <| Or.inr <| by simpa using hs.symm
    | pos => exact Or.inr <| Or.inl <| by simpa using hs.symm
  · intro hA i j
    rcases hA i j with h | h | h
    · exact ⟨0, by simpa using h.symm⟩
    · exact ⟨1, by simpa using h.symm⟩
    · exact ⟨-1, by simpa using h.symm⟩

namespace HasZeroOneNegOneEntries

/-- Entrywise expansion of `HasZeroOneNegOneEntries`. -/
theorem apply {A : Matrix m n ℤ} (hA : HasZeroOneNegOneEntries A) (i : m) (j : n) :
    A i j = 0 ∨ A i j = 1 ∨ A i j = -1 :=
  (hasZeroOneNegOneEntries_iff A).1 hA i j

/-- The entry condition `HasZeroOneNegOneEntries` is preserved by submatrices. -/
theorem submatrix {m' n' : Type*} {A : Matrix m n ℤ}
    (hA : HasZeroOneNegOneEntries A) (row : m' → m) (col : n' → n) :
    HasZeroOneNegOneEntries (A.submatrix row col) := by
  intro i j
  simpa using hA (row i) (col j)

end HasZeroOneNegOneEntries

namespace Matrix.IsTotallyUnimodular

/-- Total unimodularity forces every entry to be `0`, `1`, or `-1`. -/
theorem hasZeroOneNegOneEntries {A : Matrix m n ℤ} (hA : A.IsTotallyUnimodular) :
    HasZeroOneNegOneEntries A := by
  intro i j
  simpa using hA.apply i j

end Matrix.IsTotallyUnimodular

end ZeroOneNegOneEntries

end
