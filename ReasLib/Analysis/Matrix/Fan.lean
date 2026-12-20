/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Matrix.Spectrum
public import ReasLib.Analysis.Matrix.DoublyStochastic
public import ReasLib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Tactic.Ring

/-!
# Fan's trace inequality for symmetric matrices

The trace pairing of two real symmetric matrices is at most the dot
product of their ordered eigenvalue lists. Equality holds exactly
when one orthogonal basis diagonalizes both matrices with their
eigenvalues in the prescribed order.

The proof reduces the trace pairing to the action of a doubly stochastic
matrix formed by squaring the entries of the orthogonal change of basis.
Rearrangement bounds and their equality conditions give the inequality
and the common diagonalization.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 7.
-/

section

open Matrix
open scoped BigOperators Matrix

noncomputable section

@[expose] public section

variable {n : ℕ}

/-- Permutation matrices over `ℝ` lie in the orthogonal group. -/
private lemma fan_permMatrix_mem_orthogonalGroup (σ : Equiv.Perm (Fin n)) :
    σ.permMatrix ℝ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  -- Orthogonality reduces to the permutation matrix times its transpose being the identity.
  refine
    (Matrix.mem_orthogonalGroup_iff
      (A := (σ.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ)) (R := ℝ)).2 ?_
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul]
  simp

/-- Conjugating a reindexed matrix by the permutation matrix of the
reindexing permutation recovers the original matrix. -/
private lemma fan_permMatrix_conj_reindex
    (σ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ) :
    (σ.permMatrix ℝ) * Matrix.reindex σ σ A * ((σ.permMatrix ℝ)ᵀ) = A := by
  have hleft :
      (σ.permMatrix ℝ) * Matrix.reindex σ σ A = (Matrix.reindex σ σ A).submatrix σ id := by
    simpa [Equiv.Perm.permMatrix] using
      (PEquiv.toMatrix_toPEquiv_mul (α := ℝ) (f := σ) (M := Matrix.reindex σ σ A))
  -- Multiply once on the left and once on the right to undo both reindexings.
  rw [show (σ.permMatrix ℝ) * Matrix.reindex σ σ A * ((σ.permMatrix ℝ)ᵀ) =
      ((σ.permMatrix ℝ) * Matrix.reindex σ σ A) * ((σ⁻¹).permMatrix ℝ) by
        simp]
  rw [hleft]
  ext i j
  rw [PEquiv.mul_toMatrix_apply,
    show ((Equiv.toPEquiv (σ⁻¹)).symm j) = some (σ j) by rfl]
  simp [Matrix.reindex_apply]

/-- Conjugating a diagonal matrix by a permutation matrix reindexes the
diagonal entries by that permutation. -/
private lemma fan_permMatrix_conj_diagonal
    (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    (σ.permMatrix ℝ) * diagonal x * ((σ.permMatrix ℝ)ᵀ) = diagonal (x ∘ σ) := by
  have hleft :
      (σ.permMatrix ℝ) * diagonal x = (diagonal x).submatrix σ id := by
    simpa [Equiv.Perm.permMatrix] using
      (PEquiv.toMatrix_toPEquiv_mul (α := ℝ) (f := σ) (M := diagonal x))
  -- The permutation matrix just reindexes the diagonal labels.
  rw [show (σ.permMatrix ℝ) * diagonal x * ((σ.permMatrix ℝ)ᵀ) =
      ((σ.permMatrix ℝ) * diagonal x) * ((σ⁻¹).permMatrix ℝ) by
        simp]
  rw [hleft]
  ext i j
  rw [PEquiv.mul_toMatrix_apply,
    show ((Equiv.toPEquiv (σ⁻¹)).symm j) = some (σ j) by rfl]
  simp [Matrix.diagonal]

/-- After conjugating the permutation support by the common reindexing
that identifies the Hermitian `eigenvalues` with the ordered `eigenvalues₀` coordinates,
every positive-weight permutation remains a rearrangement equality case in the ordered basis. -/
private lemma fan_equality_implies_positive_weight_perm_monovary_ordered
    {X Y : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (w : Equiv.Perm (Fin n) → ℝ) (σ₀ : Equiv.Perm (Fin n))
    (hX_reindex : hX.eigenvalues = symmetricMatrices.orderedEigenvalues (⟨X, hX.isSelfAdjoint⟩ : symmetricMatrices n) ∘ σ₀)
    (hY_reindex : hY.eigenvalues = symmetricMatrices.orderedEigenvalues (⟨Y, hY.isSelfAdjoint⟩ : symmetricMatrices n) ∘ σ₀)
    (hPermMonovary : ∀ σ, 0 < w σ → Monovary hX.eigenvalues (hY.eigenvalues ∘ σ)) :
    ∀ π, 0 < w (σ₀.symm.permCongr π) →
      Monovary (symmetricMatrices.orderedEigenvalues (⟨X, hX.isSelfAdjoint⟩ : symmetricMatrices n)) (symmetricMatrices.orderedEigenvalues (⟨Y, hY.isSelfAdjoint⟩ : symmetricMatrices n) ∘ π) := by
  intro π hπ
  let xOrd := symmetricMatrices.orderedEigenvalues (⟨X, hX.isSelfAdjoint⟩ : symmetricMatrices n)
  let yOrd := symmetricMatrices.orderedEigenvalues (⟨Y, hY.isSelfAdjoint⟩ : symmetricMatrices n)
  have hraw : Monovary hX.eigenvalues (hY.eigenvalues ∘ (σ₀.symm.permCongr π)) :=
    hPermMonovary (σ₀.symm.permCongr π) hπ
  have hraw' : Monovary (xOrd ∘ σ₀) ((yOrd ∘ σ₀) ∘ (σ₀.symm.permCongr π)) := by
    -- Rewrite the theorem-level eigenvalue coordinates into the ordered coordinates.
    simpa [xOrd, yOrd, hX_reindex, hY_reindex, Function.comp_assoc] using hraw
  -- Reindex the inequality witnesses pointwise by `σ₀.symm` to land in the ordered coordinates.
  intro i j hij
  have hij' :
      ((yOrd ∘ σ₀) ∘ (σ₀.symm.permCongr π)) (σ₀.symm i) <
        ((yOrd ∘ σ₀) ∘ (σ₀.symm.permCongr π)) (σ₀.symm j) := by
    simpa [Function.comp_assoc] using! hij
  have hle := hraw' hij'
  simpa [Function.comp_assoc] using! hle

/-- The ordered orthostochastic identity upgrades a zero entry of the
transported Birkhoff matrix into an actual zero entry of the ordered relative orthogonal matrix. -/
private lemma ordered_orthostochastic_entry_eq_zero_of_zero_pattern
    (wOrd : Equiv.Perm (Fin n) → ℝ) (QOrd : Matrix (Fin n) (Fin n) ℝ)
    (hPOrd : ((∑ π, wOrd π • π.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = fun i j => (QOrd i j) ^ 2)
    {i j : Fin n}
    (hzero : (((∑ π, wOrd π • π.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j) = 0) :
    QOrd i j = 0 := by
  -- Over `ℝ`, a squared matrix entry vanishes exactly when the entry itself vanishes.
  have hsquare : (QOrd i j) ^ 2 = 0 := by
    simpa [hPOrd] using hzero
  exact sq_eq_zero_iff.mp hsquare

/-- Strict-cut zero patterns of an entrywise-square permutation expansion force the conjugated
prefix matrix to vanish on the corresponding off-block rectangles. -/
private lemma ordered_zero_pattern_to_prefix_projector_off_block_zero_of_strict_cut
    (wOrd : Equiv.Perm (Fin n) → ℝ) (xOrd yOrd : Fin n → ℝ)
    (hZeroPatternOrd :
      ∀ (m r : Fin n) (hm : (m : ℕ) + 1 < n) (hr : (r : ℕ) + 1 < n),
        yOrd m > yOrd ⟨m.1 + 1, hm⟩ →
          xOrd r > xOrd ⟨r.1 + 1, hr⟩ →
            ((m ≤ r → ∀ ⦃i j : Fin n⦄, r < i → j ≤ m →
                (((∑ π, wOrd π • π.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j) = 0) ∧
              (r < m → ∀ ⦃i j : Fin n⦄, i ≤ r → m < j →
                (((∑ π, wOrd π • π.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j) = 0)))
    (QOrd : Matrix (Fin n) (Fin n) ℝ)
    (hQOrd_left : QOrd * QOrdᵀ = 1)
    (hPOrd : ((∑ π, wOrd π • π.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = fun i j => (QOrd i j) ^ 2)
    (m r : Fin n) (hm : (m : ℕ) + 1 < n) (hr : (r : ℕ) + 1 < n)
    (hgapY : yOrd m > yOrd ⟨m.1 + 1, hm⟩)
    (hgapX : xOrd r > xOrd ⟨r.1 + 1, hr⟩) :
    ((m ≤ r → ∀ ⦃i j : Fin n⦄, r < i → j ≤ m →
        ((QOrd * diagonal (fun k : Fin n => if k ≤ m then (1 : ℝ) else 0) * QOrdᵀ) i j) = 0) ∧
      (r < m → ∀ ⦃i j : Fin n⦄, i ≤ r → r < j →
        ((QOrd * diagonal (fun k : Fin n => if k ≤ m then (1 : ℝ) else 0) * QOrdᵀ) i j) = 0)) := by
  constructor
  · intro hmr i j hi hj
    -- On the lower-left forbidden rectangle, each prefix summand already vanishes entrywise.
    rw [ordered_prefix_projector_entry]
    apply Finset.sum_eq_zero
    intro k hk
    by_cases hkm : k ≤ m
    · have hPzero : (((∑ π, wOrd π • π.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i k) = 0 :=
        (hZeroPatternOrd m r hm hr hgapY hgapX).1 hmr hi hkm
      have hQzero : QOrd i k = 0 :=
        ordered_orthostochastic_entry_eq_zero_of_zero_pattern wOrd QOrd hPOrd hPzero
      simp [hkm, hQzero]
    · simp [hkm]
  · intro hrm i j hi hj
    -- On the upper-right rectangle, the tail entries of row `i` vanish, so the prefix projector
    -- equals the full row inner product, which is zero for distinct orthogonal rows.
    rw [ordered_prefix_projector_entry]
    calc
      ∑ k, (if k ≤ m then (1 : ℝ) else 0) * QOrd i k * QOrd j k
        = ∑ k, QOrd i k * QOrd j k := by
            apply Finset.sum_congr rfl
            intro k hk
            by_cases hkm : k ≤ m
            · simp [hkm]
            · have hmk : m < k := lt_of_not_ge hkm
              have hPzero : (((∑ π, wOrd π • π.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i k) = 0 :=
                (hZeroPatternOrd m r hm hr hgapY hgapX).2 hrm hi hmk
              have hQzero : QOrd i k = 0 :=
                ordered_orthostochastic_entry_eq_zero_of_zero_pattern wOrd QOrd hPOrd hPzero
              simp [hkm, hQzero]
      _ = 0 := by
            have hij : i ≠ j := by
              intro hijEq
              subst hijEq
              exact not_lt_of_ge hi hj
            exact ordered_relative_row_inner_eq_zero QOrd hQOrd_left hij

/-- Strict-cut zero patterns force conjugated prefix matrices to vanish between distinct levels
of an antitone sequence. -/
private lemma ordered_zero_pattern_to_prefix_projector_off_block_zero
    (wOrd : Equiv.Perm (Fin n) → ℝ) (xOrd yOrd : Fin n → ℝ)
    (hxOrd : Antitone xOrd)
    (hZeroPatternOrd :
      ∀ (m r : Fin n) (hm : (m : ℕ) + 1 < n) (hr : (r : ℕ) + 1 < n),
        yOrd m > yOrd ⟨m.1 + 1, hm⟩ →
          xOrd r > xOrd ⟨r.1 + 1, hr⟩ →
            ((m ≤ r → ∀ ⦃i j : Fin n⦄, r < i → j ≤ m →
                (((∑ π, wOrd π • π.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j) = 0) ∧
              (r < m → ∀ ⦃i j : Fin n⦄, i ≤ r → m < j →
                (((∑ π, wOrd π • π.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j) = 0)))
    (QOrd : Matrix (Fin n) (Fin n) ℝ)
    (hQOrd_left : QOrd * QOrdᵀ = 1)
    (hPOrd : ((∑ π, wOrd π • π.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = fun i j => (QOrd i j) ^ 2)
    (m : Fin n) (hm : (m : ℕ) + 1 < n)
    (hgapY : yOrd m > yOrd ⟨m.1 + 1, hm⟩) :
    ∀ i j, xOrd i ≠ xOrd j →
      ((QOrd * diagonal (fun k : Fin n => if k ≤ m then (1 : ℝ) else 0) * QOrdᵀ) i j) = 0 := by
  intro i j hij
  by_cases hij_lt : i < j
  · obtain ⟨r, hr, hir, hrj, hgapX⟩ :=
      antitone_distinct_values_have_strict_cut_between hxOrd hij_lt hij
    by_cases hrm : r < m
    · -- When the strict `xOrd`-cut lies before `m`, the existing projector rectangle already
      -- contains the off-block entry `(i,j)`.
      exact (ordered_zero_pattern_to_prefix_projector_off_block_zero_of_strict_cut
        wOrd xOrd yOrd hZeroPatternOrd QOrd hQOrd_left hPOrd m r hm hr hgapY hgapX).2 hrm
          hir hrj
    · have hmr : m ≤ r := le_of_not_gt hrm
      -- When `m ≤ r`, every prefix column of row `j` already vanishes in the orthostochastic
      -- matrix, so the full projector entry `(i,j)` is zero termwise.
      rw [ordered_prefix_projector_entry]
      apply Finset.sum_eq_zero
      intro k hk
      by_cases hkm : k ≤ m
      · have hPzero :
            (((∑ π, wOrd π • π.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) j k) = 0 :=
          (hZeroPatternOrd m r hm hr hgapY hgapX).1 hmr hrj hkm
        have hQzero : QOrd j k = 0 :=
          ordered_orthostochastic_entry_eq_zero_of_zero_pattern wOrd QOrd hPOrd hPzero
        simp [hkm, hQzero]
      · simp [hkm]
  · have hne_ij : i ≠ j := by
        intro hEq
        apply hij
        simpa [hEq]
    have hji : j < i := lt_of_le_of_ne (le_of_not_gt hij_lt) (Ne.symm hne_ij)
    obtain ⟨r, hr, hjr, hri, hgapX⟩ :=
      antitone_distinct_values_have_strict_cut_between hxOrd hji hij.symm
    by_cases hrm : r < m
    · have hzero_ji :
          ((QOrd * diagonal (fun k : Fin n => if k ≤ m then (1 : ℝ) else 0) * QOrdᵀ) j i) = 0 :=
        (ordered_zero_pattern_to_prefix_projector_off_block_zero_of_strict_cut
          wOrd xOrd yOrd hZeroPatternOrd QOrd hQOrd_left hPOrd m r hm hr hgapY hgapX).2
            hrm hjr hri
      simpa [ordered_prefix_projector_entry_symm QOrd m j i] using hzero_ji
    · have hmr : m ≤ r := le_of_not_gt hrm
      -- In the complementary case, the prefix columns of row `i` vanish termwise.
      rw [ordered_prefix_projector_entry]
      apply Finset.sum_eq_zero
      intro k hk
      by_cases hkm : k ≤ m
      · have hPzero :
            (((∑ π, wOrd π • π.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i k) = 0 :=
          (hZeroPatternOrd m r hm hr hgapY hgapX).1 hmr hri hkm
        have hQzero : QOrd i k = 0 :=
          ordered_orthostochastic_entry_eq_zero_of_zero_pattern wOrd QOrd hPOrd hPzero
        simp [hkm, hQzero]
      · simp [hkm]

/-- A conjugated strict-prefix matrix commutes with a diagonal matrix when the entrywise-square
expansion satisfies the strict-cut zero patterns. -/
private lemma ordered_prefix_projector_commutes_with_diagonal
    (wOrd : Equiv.Perm (Fin n) → ℝ) (xOrd yOrd : Fin n → ℝ)
    (hxOrd : Antitone xOrd)
    (hZeroPatternOrd :
      ∀ (m r : Fin n) (hm : (m : ℕ) + 1 < n) (hr : (r : ℕ) + 1 < n),
        yOrd m > yOrd ⟨m.1 + 1, hm⟩ →
          xOrd r > xOrd ⟨r.1 + 1, hr⟩ →
            ((m ≤ r → ∀ ⦃i j : Fin n⦄, r < i → j ≤ m →
                (((∑ π, wOrd π • π.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j) = 0) ∧
              (r < m → ∀ ⦃i j : Fin n⦄, i ≤ r → m < j →
                (((∑ π, wOrd π • π.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j) = 0)))
    (QOrd : Matrix (Fin n) (Fin n) ℝ)
    (hQOrd_left : QOrd * QOrdᵀ = 1)
    (hPOrd : ((∑ π, wOrd π • π.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = fun i j => (QOrd i j) ^ 2)
    (m : Fin n) (hm : (m : ℕ) + 1 < n)
    (hgapY : yOrd m > yOrd ⟨m.1 + 1, hm⟩) :
    Commute (diagonal xOrd)
      (QOrd * diagonal (fun k : Fin n => if k ≤ m then (1 : ℝ) else 0) * QOrdᵀ) := by
  -- Package the entrywise off-block vanishing into the clean commutation interface.
  refine (diagonal_commute_iff_off_block_zero xOrd
    (QOrd * diagonal (fun k : Fin n => if k ≤ m then (1 : ℝ) else 0) * QOrdᵀ)).2 ?_
  intro i j hij
  exact ordered_zero_pattern_to_prefix_projector_off_block_zero
    wOrd xOrd yOrd hxOrd hZeroPatternOrd QOrd hQOrd_left hPOrd m hm hgapY i j hij

/-- The strict-prefix equality data rewrites the trace pairing against an
ordered prefix projector as the expected ordered prefix sum of `xOrd`. -/
private lemma ordered_prefix_projector_trace_eq_prefix_sum
    (wOrd : Equiv.Perm (Fin n) → ℝ) (xOrd yOrd : Fin n → ℝ)
    (QOrd : Matrix (Fin n) (Fin n) ℝ)
    (hPOrd : ((∑ π, wOrd π • π.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = fun i j => (QOrd i j) ^ 2)
    (hIndicatorEqOrd :
      ∀ (m : Fin n) (hm : (m : ℕ) + 1 < n),
        yOrd m > yOrd ⟨m.1 + 1, hm⟩ →
          dotProduct xOrd
              (((∑ π, wOrd π • π.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ
                (fun i => if i ≤ m then (1 : ℝ) else 0)) =
            dotProduct xOrd (fun i => if i ≤ m then (1 : ℝ) else 0))
    (m : Fin n) (hm : (m : ℕ) + 1 < n)
    (hgapY : yOrd m > yOrd ⟨m.1 + 1, hm⟩) :
    trace (diagonal xOrd *
        (QOrd * diagonal (fun k : Fin n => if k ≤ m then (1 : ℝ) else 0) * QOrdᵀ)) =
      dotProduct xOrd (fun i => if i ≤ m then (1 : ℝ) else 0) := by
  let e : Fin n → ℝ := fun i => if i ≤ m then (1 : ℝ) else 0
  -- Expand the trace against the projector entrywise so the orthostochastic weights become
  -- visible and can be rewritten by the transported Birkhoff identity.
  calc
    trace (diagonal xOrd * (QOrd * diagonal e * QOrdᵀ))
      = ∑ i, xOrd i * ∑ k, e k * (QOrd i k) ^ 2 := by
          rw [Matrix.trace]
          apply Finset.sum_congr rfl
          intro i hi
          have hentry :
              ((QOrd * diagonal e * QOrdᵀ) i i) = ∑ k, e k * (QOrd i k) ^ 2 := by
            rw [ordered_prefix_projector_entry]
            apply Finset.sum_congr rfl
            intro k hk
            ring
          have hmul :
              ((diagonal xOrd * (QOrd * diagonal e * QOrdᵀ)) i i) =
                xOrd i * ((QOrd * diagonal e * QOrdᵀ) i i) := by
            simp [Matrix.mul_apply, Matrix.diagonal]
          rw [show (diagonal xOrd * (QOrd * diagonal e * QOrdᵀ)).diag i =
              ((diagonal xOrd * (QOrd * diagonal e * QOrdᵀ)) i i) by rfl,
            hmul, hentry]
    _ = dotProduct xOrd (((fun i j : Fin n => (QOrd i j) ^ 2 : Matrix (Fin n) (Fin n) ℝ) *ᵥ e)) := by
          simp [Matrix.mulVec, dotProduct, e, mul_assoc, Finset.mul_sum]
    _ = dotProduct xOrd ((((∑ π, wOrd π • π.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ e)) := by
          rw [hPOrd]
    _ = dotProduct xOrd e := hIndicatorEqOrd m hm hgapY

/-- Conjugating `diagonal xOrd` by the ordered relative orthogonal matrix
turns the strict-prefix commutation data into genuine commutation with `diagonal yOrd`. -/
private lemma ordered_conjugate_commutes_with_ordered_y_diagonal
    (xOrd yOrd : Fin n → ℝ) (QOrd : Matrix (Fin n) (Fin n) ℝ)
    (hyOrd_antitone : Antitone yOrd)
    (hQOrd_right : QOrdᵀ * QOrd = 1)
    (hPrefixCommute :
      ∀ (m : Fin n) (hm : (m : ℕ) + 1 < n),
        yOrd m > yOrd ⟨m.1 + 1, hm⟩ →
          Commute (diagonal xOrd)
            (QOrd * diagonal (fun k : Fin n => if k ≤ m then (1 : ℝ) else 0) * QOrdᵀ)) :
    Commute (QOrdᵀ * diagonal xOrd * QOrd) (diagonal yOrd) := by
  let C : Matrix (Fin n) (Fin n) ℝ := QOrdᵀ * diagonal xOrd * QOrd
  have hdiag : Commute (diagonal yOrd) C :=
    (diagonal_commute_iff_off_block_zero yOrd C).2 <| by
      intro i j hij
      by_cases hij_lt : i < j
      · -- A strict drop of `yOrd` between `i` and `j` is detected by one strict prefix cut.
        obtain ⟨m, hm, him, hmj, hgap⟩ :=
          antitone_distinct_values_have_strict_cut_between hyOrd_antitone hij_lt hij
        let e : Fin n → ℝ := fun k => if k ≤ m then (1 : ℝ) else 0
        have hcommE : Commute C (diagonal e) := by
          -- Conjugate the proven prefix-projector commutation identity back to the ordered basis.
          dsimp [C]
          calc
            (QOrdᵀ * diagonal xOrd * QOrd) * diagonal e
              = QOrdᵀ * (diagonal xOrd * (QOrd * diagonal e * QOrdᵀ)) * QOrd := by
                  simp [Matrix.mul_assoc, hQOrd_right]
            _ = QOrdᵀ * ((QOrd * diagonal e * QOrdᵀ) * diagonal xOrd) * QOrd := by
                  rw [(hPrefixCommute m hm hgap).eq]
            _ = ((QOrdᵀ * QOrd) * diagonal e) * (QOrdᵀ * diagonal xOrd * QOrd) := by
                  simp [Matrix.mul_assoc]
            _ = diagonal e * (QOrdᵀ * diagonal xOrd * QOrd) := by
                  simp [hQOrd_right]
        exact (diagonal_commute_iff_off_block_zero e C).1 hcommE.symm i j (by
          simp [e, him, not_le_of_gt hmj])
      · have hne : i ≠ j := by
          intro hEq
          apply hij
          simp [hEq]
        have hji : j < i := lt_of_le_of_ne (le_of_not_gt hij_lt) (Ne.symm hne)
        -- Swapping the indices reduces the second case to the same strict-cut argument.
        obtain ⟨m, hm, hjm, hmi, hgap⟩ :=
          antitone_distinct_values_have_strict_cut_between hyOrd_antitone hji hij.symm
        let e : Fin n → ℝ := fun k => if k ≤ m then (1 : ℝ) else 0
        have hcommE : Commute C (diagonal e) := by
          -- The same conjugation identity handles the reversed off-block position.
          dsimp [C]
          calc
            (QOrdᵀ * diagonal xOrd * QOrd) * diagonal e
              = QOrdᵀ * (diagonal xOrd * (QOrd * diagonal e * QOrdᵀ)) * QOrd := by
                  simp [Matrix.mul_assoc, hQOrd_right]
            _ = QOrdᵀ * ((QOrd * diagonal e * QOrdᵀ) * diagonal xOrd) * QOrd := by
                  rw [(hPrefixCommute m hm hgap).eq]
            _ = ((QOrdᵀ * QOrd) * diagonal e) * (QOrdᵀ * diagonal xOrd * QOrd) := by
                  simp [Matrix.mul_assoc]
            _ = diagonal e * (QOrdᵀ * diagonal xOrd * QOrd) := by
                  simp [hQOrd_right]
        exact (diagonal_commute_iff_off_block_zero e C).1 hcommE.symm i j (by
          simp [e, hjm, not_le_of_gt hmi])
  exact hdiag.symm

/-- Commuting the ordered conjugate with `diagonal yOrd` forces every
entry across different `yOrd`-values to vanish. -/
private lemma ordered_conjugate_off_block_zero_of_y_distinct
    (xOrd yOrd : Fin n → ℝ) (QOrd : Matrix (Fin n) (Fin n) ℝ)
    (hComm : Commute (QOrdᵀ * diagonal xOrd * QOrd) (diagonal yOrd)) :
    let C : Matrix (Fin n) (Fin n) ℝ := QOrdᵀ * diagonal xOrd * QOrd
    ∀ i j : Fin n, yOrd i ≠ yOrd j → C i j = 0 := by
  intro C i j hij
  -- Turn the matrix commutation statement directly into the entrywise off-block vanishing claim.
  exact (diagonal_commute_iff_off_block_zero yOrd C).1 hComm.symm i j hij

/-- A simultaneous diagonalization in permuted relative coordinates transports to a common
orthogonal diagonalization in the original coordinates. -/
private lemma ordered_transport_common_diagonalization_to_theorem_coordinates
    (X Y : symmetricMatrices n)
    (hX : (X : Matrix (Fin n) (Fin n) ℝ).IsHermitian) (hY : (Y : Matrix (Fin n) (Fin n) ℝ).IsHermitian)
    (U W Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (hQ : (Q : Matrix (Fin n) (Fin n) ℝ) = (U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (W : Matrix (Fin n) (Fin n) ℝ))
    (hdiagX : (X : Matrix (Fin n) (Fin n) ℝ) = (U : Matrix (Fin n) (Fin n) ℝ) * diagonal hX.eigenvalues * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (hdiagY : (Y : Matrix (Fin n) (Fin n) ℝ) = (W : Matrix (Fin n) (Fin n) ℝ) * diagonal hY.eigenvalues * (W : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (σ₀ : Equiv.Perm (Fin n))
    (xOrd yOrd : Fin n → ℝ)
    (hX_reindex : hX.eigenvalues = xOrd ∘ σ₀)
    (hY_reindex : hY.eigenvalues = yOrd ∘ σ₀)
    (QOrd : Matrix (Fin n) (Fin n) ℝ)
    (hQOrd_def : QOrd = Matrix.reindex σ₀ σ₀ (Q : Matrix (Fin n) (Fin n) ℝ))
    (SOrd : Matrix.orthogonalGroup (Fin n) ℝ)
    (hDiagCOrd : (QOrdᵀ * diagonal xOrd * QOrd : Matrix (Fin n) (Fin n) ℝ) =
      (SOrd : Matrix (Fin n) (Fin n) ℝ) * diagonal xOrd * ((SOrd : Matrix (Fin n) (Fin n) ℝ)ᵀ))
    (hDiagDOrd : (diagonal yOrd : Matrix (Fin n) (Fin n) ℝ) =
      (SOrd : Matrix (Fin n) (Fin n) ℝ) * diagonal yOrd * ((SOrd : Matrix (Fin n) (Fin n) ℝ)ᵀ)) :
    ∃ V : orthogonalGroup (Fin n) ℝ,
      (X : Matrix (Fin n) (Fin n) ℝ) = (V : Matrix (Fin n) (Fin n) ℝ) * diagonal hX.eigenvalues * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ ∧
        (Y : Matrix (Fin n) (Fin n) ℝ) = (V : Matrix (Fin n) (Fin n) ℝ) * diagonal hY.eigenvalues * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  let Pmat : Matrix (Fin n) (Fin n) ℝ := σ₀.permMatrix ℝ
  let Pperm : Matrix.orthogonalGroup (Fin n) ℝ := ⟨Pmat, fan_permMatrix_mem_orthogonalGroup σ₀⟩
  let T : Matrix.orthogonalGroup (Fin n) ℝ := Pperm * SOrd * Pperm⁻¹
  let V : Matrix.orthogonalGroup (Fin n) ℝ := W * T
  have hPmat_diagX : Pmat * diagonal xOrd * Pmatᵀ = diagonal hX.eigenvalues := by
    -- The theorem-order diagonal is the permutation conjugate of the ordered one.
    simpa [Pmat, hX_reindex, Function.comp_apply] using fan_permMatrix_conj_diagonal σ₀ xOrd
  have hPmat_diagY : Pmat * diagonal yOrd * Pmatᵀ = diagonal hY.eigenvalues := by
    -- The same permutation transport identifies the theorem-order `Y` diagonal.
    simpa [Pmat, hY_reindex, Function.comp_apply] using fan_permMatrix_conj_diagonal σ₀ yOrd
  have hPmat_QOrd : Pmat * QOrd * Pmatᵀ = (Q : Matrix (Fin n) (Fin n) ℝ) := by
    -- Conjugating the reindexed relative orthogonal matrix returns the original `Q`.
    simpa [Pmat, hQOrd_def] using fan_permMatrix_conj_reindex σ₀ (Q : Matrix (Fin n) (Fin n) ℝ)
  have hPmat_QOrd_t : Pmat * QOrdᵀ * Pmatᵀ = (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    -- The same permutation transport applies to the transposed relative matrix.
    simpa [Pmat, hQOrd_def, Matrix.transpose_submatrix] using
      fan_permMatrix_conj_reindex σ₀ ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)
  have hT_matrix : (T : Matrix (Fin n) (Fin n) ℝ) = Pmat * (SOrd : Matrix (Fin n) (Fin n) ℝ) * Pmatᵀ := by
    -- Unfold the orthogonal-group conjugation into the underlying matrix product.
    simp [T, Pperm, Pmat, Matrix.star_eq_conjTranspose, Matrix.transpose_permMatrix,
      Matrix.mul_assoc]
  have hPmat_right : Pmatᵀ * Pmat = (1 : Matrix (Fin n) (Fin n) ℝ) := by
    -- The permutation matrix also satisfies the right orthogonality relation.
    dsimp [Pmat]
    rw [Matrix.transpose_permMatrix]
    calc
      (σ₀⁻¹).permMatrix ℝ * σ₀.permMatrix ℝ =
          (σ₀ * σ₀⁻¹).permMatrix ℝ :=
        (Matrix.permMatrix_mul (R := ℝ) (σ := σ₀) (τ := σ₀⁻¹)).symm
      _ = 1 := by simp
  have hQt : (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ = (W : Matrix (Fin n) (Fin n) ℝ)ᵀ * (U : Matrix (Fin n) (Fin n) ℝ) := by
    -- Transpose the relative-basis identity `Q = Uᵀ W`.
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hQ
  have hQ_diagX :
      (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * diagonal hX.eigenvalues * (Q : Matrix (Fin n) (Fin n) ℝ) = (W : Matrix (Fin n) (Fin n) ℝ)ᵀ * (X : Matrix (Fin n) (Fin n) ℝ) * (W : Matrix (Fin n) (Fin n) ℝ) := by
    -- In the `W` basis, `X` is exactly the relative conjugate by `Q = Uᵀ W`.
    calc
      (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * diagonal hX.eigenvalues * (Q : Matrix (Fin n) (Fin n) ℝ)
        = ((W : Matrix (Fin n) (Fin n) ℝ)ᵀ * (U : Matrix (Fin n) (Fin n) ℝ)) * diagonal hX.eigenvalues * ((U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (W : Matrix (Fin n) (Fin n) ℝ)) := by
            rw [hQt, hQ]
      _ = (W : Matrix (Fin n) (Fin n) ℝ)ᵀ * ((U : Matrix (Fin n) (Fin n) ℝ) * diagonal hX.eigenvalues * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ) * (W : Matrix (Fin n) (Fin n) ℝ) := by
            simp [Matrix.mul_assoc]
      _ = (W : Matrix (Fin n) (Fin n) ℝ)ᵀ * (X : Matrix (Fin n) (Fin n) ℝ) * (W : Matrix (Fin n) (Fin n) ℝ) := by
            simpa [hdiagX]
  have hTdiagY :
      diagonal hY.eigenvalues = (T : Matrix (Fin n) (Fin n) ℝ) * diagonal hY.eigenvalues * ((T : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
    -- Transport the ordered `Y` diagonalization through the fixed theorem-order permutation.
    rw [hT_matrix]
    refine Eq.symm ?_
    calc
      (Pmat * (SOrd : Matrix (Fin n) (Fin n) ℝ) * Pmatᵀ) * diagonal hY.eigenvalues *
          ((Pmat * (SOrd : Matrix (Fin n) (Fin n) ℝ) * Pmatᵀ)ᵀ)
        = (Pmat * (SOrd : Matrix (Fin n) (Fin n) ℝ) * Pmatᵀ) * (Pmat * diagonal yOrd * Pmatᵀ) *
            ((Pmat * (SOrd : Matrix (Fin n) (Fin n) ℝ) * Pmatᵀ)ᵀ) := by
            rw [hPmat_diagY.symm]
      _ = Pmat * (SOrd : Matrix (Fin n) (Fin n) ℝ) * (Pmatᵀ * Pmat) * diagonal yOrd * (Pmatᵀ * Pmat) *
            ((SOrd : Matrix (Fin n) (Fin n) ℝ)ᵀ) * Pmatᵀ := by
            simp [Matrix.mul_assoc]
      _ = Pmat * ((SOrd : Matrix (Fin n) (Fin n) ℝ) * diagonal yOrd * ((SOrd : Matrix (Fin n) (Fin n) ℝ)ᵀ)) * Pmatᵀ := by
            simp [Matrix.mul_assoc, hPmat_right]
      _ = diagonal hY.eigenvalues := by
            rw [← hDiagDOrd, hPmat_diagY]
  have hTdiagX :
      (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * diagonal hX.eigenvalues * (Q : Matrix (Fin n) (Fin n) ℝ) =
        (T : Matrix (Fin n) (Fin n) ℝ) * diagonal hX.eigenvalues * ((T : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
    -- The ordered common diagonalizer for `QOrdᵀ diag(xOrd) QOrd` transports to the theorem
    -- coordinates by the same permutation conjugation.
    rw [hT_matrix]
    refine Eq.symm ?_
    calc
      (Pmat * (SOrd : Matrix (Fin n) (Fin n) ℝ) * Pmatᵀ) * diagonal hX.eigenvalues *
          ((Pmat * (SOrd : Matrix (Fin n) (Fin n) ℝ) * Pmatᵀ)ᵀ)
        = (Pmat * (SOrd : Matrix (Fin n) (Fin n) ℝ) * Pmatᵀ) * (Pmat * diagonal xOrd * Pmatᵀ) *
            ((Pmat * (SOrd : Matrix (Fin n) (Fin n) ℝ) * Pmatᵀ)ᵀ) := by
            rw [hPmat_diagX.symm]
      _ = Pmat * (SOrd : Matrix (Fin n) (Fin n) ℝ) * (Pmatᵀ * Pmat) * diagonal xOrd * (Pmatᵀ * Pmat) *
            ((SOrd : Matrix (Fin n) (Fin n) ℝ)ᵀ) * Pmatᵀ := by
            simp [Matrix.mul_assoc]
      _ = Pmat * ((SOrd : Matrix (Fin n) (Fin n) ℝ) * diagonal xOrd * ((SOrd : Matrix (Fin n) (Fin n) ℝ)ᵀ)) * Pmatᵀ := by
            simp [Matrix.mul_assoc, hPmat_right]
      _ = Pmat * (QOrdᵀ * diagonal xOrd * QOrd) * Pmatᵀ := by
            rw [← hDiagCOrd]
      _ = Pmat * QOrdᵀ * (Pmatᵀ * Pmat) * diagonal xOrd * (Pmatᵀ * Pmat) * QOrd * Pmatᵀ := by
            simp [Matrix.mul_assoc, hPmat_right]
      _ = (Pmat * QOrdᵀ * Pmatᵀ) * (Pmat * diagonal xOrd * Pmatᵀ) * (Pmat * QOrd * Pmatᵀ) := by
            simp [Matrix.mul_assoc]
      _ = (Pmat * QOrdᵀ * Pmatᵀ) * diagonal hX.eigenvalues * (Pmat * QOrd * Pmatᵀ) := by
            rw [hPmat_diagX]
      _ = (Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * diagonal hX.eigenvalues * (Q : Matrix (Fin n) (Fin n) ℝ) := by
            rw [hPmat_QOrd_t, hPmat_QOrd]
  refine ⟨V, ?_, ?_⟩
  · -- Substitute the transported `T`-diagonalization into the `W`-basis formula for `X`.
    calc
      (X : Matrix (Fin n) (Fin n) ℝ) = (W : Matrix (Fin n) (Fin n) ℝ) * ((W : Matrix (Fin n) (Fin n) ℝ)ᵀ * (X : Matrix (Fin n) (Fin n) ℝ) * (W : Matrix (Fin n) (Fin n) ℝ)) * (W : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
            have hW_left : (W : Matrix (Fin n) (Fin n) ℝ) * (W : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 :=
              (Matrix.mem_orthogonalGroup_iff (A := (W : Matrix (Fin n) (Fin n) ℝ)) (R := ℝ)).1 W.2
            calc
              (X : Matrix (Fin n) (Fin n) ℝ) = (1 : Matrix (Fin n) (Fin n) ℝ) * (X : Matrix (Fin n) (Fin n) ℝ) * (1 : Matrix (Fin n) (Fin n) ℝ) := by simp
              _ = ((W : Matrix (Fin n) (Fin n) ℝ) * (W : Matrix (Fin n) (Fin n) ℝ)ᵀ) * (X : Matrix (Fin n) (Fin n) ℝ) * ((W : Matrix (Fin n) (Fin n) ℝ) * (W : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
                    rw [hW_left]
              _ = (W : Matrix (Fin n) (Fin n) ℝ) * ((W : Matrix (Fin n) (Fin n) ℝ)ᵀ * (X : Matrix (Fin n) (Fin n) ℝ) * (W : Matrix (Fin n) (Fin n) ℝ)) * (W : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
                    simp [Matrix.mul_assoc]
      _ = (W : Matrix (Fin n) (Fin n) ℝ) * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ * diagonal hX.eigenvalues * (Q : Matrix (Fin n) (Fin n) ℝ)) * (W : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
            rw [hQ_diagX.symm]
      _ = (W : Matrix (Fin n) (Fin n) ℝ) * ((T : Matrix (Fin n) (Fin n) ℝ) * diagonal hX.eigenvalues * ((T : Matrix (Fin n) (Fin n) ℝ)ᵀ)) * (W : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
            rw [hTdiagX]
      _ = (V : Matrix (Fin n) (Fin n) ℝ) * diagonal hX.eigenvalues * ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
            simp [V, T, Matrix.mul_assoc]
  · -- The same transported theorem-order diagonalization of `Y` gives the final common witness.
    calc
      (Y : Matrix (Fin n) (Fin n) ℝ) = (W : Matrix (Fin n) (Fin n) ℝ) * diagonal hY.eigenvalues * (W : Matrix (Fin n) (Fin n) ℝ)ᵀ := hdiagY
      _ = (W : Matrix (Fin n) (Fin n) ℝ) * ((T : Matrix (Fin n) (Fin n) ℝ) * diagonal hY.eigenvalues * ((T : Matrix (Fin n) (Fin n) ℝ)ᵀ)) * (W : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
            rw [hTdiagY.symm]
      _ = (V : Matrix (Fin n) (Fin n) ℝ) * diagonal hY.eigenvalues * ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
            simp [V, T, Matrix.mul_assoc]

/-- Strict-cut pairing equalities and zero patterns of an orthostochastic permutation expansion
produce a common orthogonal diagonalization with the original eigenvalue lists. -/
private lemma ordered_fan_equality_common_diagonalization
    (X Y : symmetricMatrices n)
    (hX : (X : Matrix (Fin n) (Fin n) ℝ).IsHermitian) (hY : (Y : Matrix (Fin n) (Fin n) ℝ).IsHermitian)
    (U W : Matrix.orthogonalGroup (Fin n) ℝ)
    (Q : Matrix.orthogonalGroup (Fin n) ℝ)
    (hQ : (Q : Matrix (Fin n) (Fin n) ℝ) = (U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (W : Matrix (Fin n) (Fin n) ℝ))
    (hdiagX : (X : Matrix (Fin n) (Fin n) ℝ) = (U : Matrix (Fin n) (Fin n) ℝ) * diagonal hX.eigenvalues * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (hdiagY : (Y : Matrix (Fin n) (Fin n) ℝ) = (W : Matrix (Fin n) (Fin n) ℝ) * diagonal hY.eigenvalues * (W : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    (σ₀ : Equiv.Perm (Fin n))
    (wOrd : Equiv.Perm (Fin n) → ℝ)
    (xOrd : Fin n → ℝ) (yOrd : Fin n → ℝ)
    (hX_reindex : hX.eigenvalues = xOrd ∘ σ₀)
    (hY_reindex : hY.eigenvalues = yOrd ∘ σ₀)
    (hxOrd_antitone : Antitone xOrd)
    (hyOrd_antitone : Antitone yOrd)
    (hIndicatorEqOrd :
      ∀ (m : Fin n) (hm : (m : ℕ) + 1 < n),
        yOrd m > yOrd ⟨m.1 + 1, hm⟩ →
          dotProduct xOrd
              (((∑ π, wOrd π • π.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ
                (fun i => if i ≤ m then (1 : ℝ) else 0)) =
            dotProduct xOrd (fun i => if i ≤ m then (1 : ℝ) else 0))
    (hZeroPatternOrd :
      ∀ (m r : Fin n) (hm : (m : ℕ) + 1 < n) (hr : (r : ℕ) + 1 < n),
        yOrd m > yOrd ⟨m.1 + 1, hm⟩ →
          xOrd r > xOrd ⟨r.1 + 1, hr⟩ →
            ((m ≤ r → ∀ ⦃i j : Fin n⦄, r < i → j ≤ m →
                (((∑ π, wOrd π • π.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j) = 0) ∧
              (r < m → ∀ ⦃i j : Fin n⦄, i ≤ r → m < j →
                (((∑ π, wOrd π • π.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j) = 0)))
    (QOrd : Matrix (Fin n) (Fin n) ℝ)
    (hQOrd_def : QOrd = Matrix.reindex σ₀ σ₀ (Q : Matrix (Fin n) (Fin n) ℝ))
    (hQOrd_left : QOrd * QOrdᵀ = 1)
    (hQOrd_right : QOrdᵀ * QOrd = 1)
    (hPOrd :
      ((∑ π, wOrd π • π.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = fun i j => (QOrd i j) ^ 2) :
    ∃ V : orthogonalGroup (Fin n) ℝ,
      (X : Matrix (Fin n) (Fin n) ℝ) = (V : Matrix (Fin n) (Fin n) ℝ) * diagonal hX.eigenvalues * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ ∧
        (Y : Matrix (Fin n) (Fin n) ℝ) = (V : Matrix (Fin n) (Fin n) ℝ) * diagonal hY.eigenvalues * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  -- Route correction: the remaining work is no longer the Birkhoff transport. The missing step is
  -- to turn `hZeroPatternOrd` and `hPOrd` into commutation of ordered prefix projectors with
  -- `diagonal xOrd`, then diagonalize the ordered conjugate blockwise on the equal-`yOrd` blocks
  -- and transport the resulting ordered witness back through `σ₀`.
  have hPrefixCut :
      ∀ (m r : Fin n) (hm : (m : ℕ) + 1 < n) (hr : (r : ℕ) + 1 < n),
        yOrd m > yOrd ⟨m.1 + 1, hm⟩ →
          xOrd r > xOrd ⟨r.1 + 1, hr⟩ →
            ((m ≤ r → ∀ ⦃i j : Fin n⦄, r < i → j ≤ m →
                ((QOrd * diagonal (fun k : Fin n => if k ≤ m then (1 : ℝ) else 0) * QOrdᵀ) i j)
                  = 0) ∧
              (r < m → ∀ ⦃i j : Fin n⦄, i ≤ r → r < j →
                ((QOrd * diagonal (fun k : Fin n => if k ≤ m then (1 : ℝ) else 0) * QOrdᵀ) i j)
                  = 0)) := by
    intro m r hm hr hgapY hgapX
    -- This is the proved projector bridge at a fixed strict `xOrd`-cut and strict `yOrd`-cut.
    exact ordered_zero_pattern_to_prefix_projector_off_block_zero_of_strict_cut
      wOrd xOrd yOrd hZeroPatternOrd QOrd hQOrd_left hPOrd m r hm hr hgapY hgapX
  have hPrefixCommute :
      ∀ (m : Fin n) (hm : (m : ℕ) + 1 < n),
        yOrd m > yOrd ⟨m.1 + 1, hm⟩ →
          Commute (diagonal xOrd)
            (QOrd * diagonal (fun k : Fin n => if k ≤ m then (1 : ℝ) else 0) * QOrdᵀ) := by
    intro m hm hgapY
    -- The separator lemma upgrades the fixed-cut zero pattern to full commutation with
    -- `diagonal xOrd` for each strict `yOrd` prefix projector.
    exact ordered_prefix_projector_commutes_with_diagonal
      wOrd xOrd yOrd hxOrd_antitone hZeroPatternOrd QOrd hQOrd_left hPOrd m hm hgapY
  have hPrefixTrace :
      ∀ (m : Fin n) (hm : (m : ℕ) + 1 < n),
        yOrd m > yOrd ⟨m.1 + 1, hm⟩ →
          trace (diagonal xOrd *
            (QOrd * diagonal (fun k : Fin n => if k ≤ m then (1 : ℝ) else 0) * QOrdᵀ)) =
            dotProduct xOrd (fun i => if i ≤ m then (1 : ℝ) else 0) := by
    intro m hm hgapY
    -- The transported strict-prefix equality data now matches the trace against the ordered
    -- prefix projector exactly.
    exact ordered_prefix_projector_trace_eq_prefix_sum
      wOrd xOrd yOrd QOrd hPOrd hIndicatorEqOrd m hm hgapY
  have hOrderedConjugateCommute :
      Commute (QOrdᵀ * diagonal xOrd * QOrd) (diagonal yOrd) := by
    -- This is the proved bridge from strict-prefix commutation to full commutation with the
    -- ordered `yOrd` diagonal.
    exact ordered_conjugate_commutes_with_ordered_y_diagonal
      xOrd yOrd QOrd hyOrd_antitone hQOrd_right hPrefixCommute
  have hOrderedOffBlockZero :
      ∀ i j : Fin n, yOrd i ≠ yOrd j → (QOrdᵀ * diagonal xOrd * QOrd : Matrix (Fin n) (Fin n) ℝ) i j = 0 := by
    -- The commutation frontier now yields the concrete theorem-order block decomposition.
    exact ordered_conjugate_off_block_zero_of_y_distinct
      xOrd yOrd QOrd hOrderedConjugateCommute
  have hFiniteCommonBasis :
      let C := Matrix.toEuclideanLin (QOrdᵀ * diagonal xOrd * QOrd : Matrix (Fin n) (Fin n) ℝ)
      let D := Matrix.toEuclideanLin (diagonal yOrd : Matrix (Fin n) (Fin n) ℝ)
      ∃ (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
        (z : Fin n → ℝ) (μidx : Fin n → Module.End.Eigenvalues D),
        (∀ i, D (b i) = ((μidx i : Module.End.Eigenvalues D) : ℝ) • b i) ∧
        ∀ i, C (b i) = z i • b i := by
    -- Reindex the sigma-index common eigenbasis to a genuine `Fin n` basis for the remaining
    -- theorem-order transport step.
    exact ordered_y_block_common_eigenbasis_fin xOrd yOrd QOrd hOrderedConjugateCommute
  let C : Matrix (Fin n) (Fin n) ℝ := QOrdᵀ * diagonal xOrd * QOrd
  let D : Matrix (Fin n) (Fin n) ℝ := diagonal yOrd
  rcases hFiniteCommonBasis with ⟨b, z, μidx, hDb, hCb⟩
  let μ : Fin n → ℝ := fun i ↦ ((μidx i : Module.End.Eigenvalues (Matrix.toEuclideanLin D)) : ℝ)
  obtain ⟨S, hDiagC, hDiagD⟩ :=
    common_eigenbasis_orthogonal_diagonalization C D b z μ
      (by
        intro i
        -- The `Fin n` common eigenbasis diagonalizes the ordered conjugate `C`.
        simpa [C] using hCb i)
      (by
        intro i
        -- The same basis records the `diagonal yOrd` eigenvalue attached to each basis vector.
        simpa [D, μ] using hDb i)
  have hZMultiset : Multiset.map z Finset.univ.val = Multiset.map xOrd Finset.univ.val := by
    -- The diagonal of the ordered conjugate must be a permutation of the ordered `xOrd` list.
    simpa [C] using
      ordered_simultaneous_diagonal_multiset_eq xOrd z QOrd hQOrd_left S hDiagC
  have hμMultiset : Multiset.map μ Finset.univ.val = Multiset.map yOrd Finset.univ.val := by
    have hDiagD' : (((1 : Matrix (Fin n) (Fin n) ℝ)ᵀ) * diagonal yOrd * (1 : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
        (S : Matrix (Fin n) (Fin n) ℝ) * diagonal μ * ((S : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
      simpa [D] using hDiagD
    -- The `D`-eigenvalue labels on the common basis are exactly the `yOrd` entries as a multiset.
    simpa [μ] using
      ordered_simultaneous_diagonal_multiset_eq yOrd μ (1 : Matrix (Fin n) (Fin n) ℝ) (by simp) S hDiagD'
  have hColumnSupport :
      ∀ i j : Fin n, yOrd i ≠ μ j → (S : Matrix (Fin n) (Fin n) ℝ) i j = 0 := by
    -- The explicit common diagonalizer now comes with the concrete fiber-support control needed
    -- for the reindexing-to-theorem-order step.
    simpa [D] using
      ordered_common_diagonalizer_column_support_on_y_fiber yOrd μ S hDiagD
  let τμ : Equiv.Perm (Fin n) := Tuple.sort (OrderDual.toDual ∘ μ)
  have hμ_sorted : μ ∘ τμ = yOrd := by
    -- The canonical decreasing sort of `μ` is already forced to be the theorem-order tuple
    -- `yOrd`, because both are antitone representatives of the same multiset.
    exact sort_toDual_eq_of_antitone_multiset_eq hyOrd_antitone hμMultiset
  have hTraceCommon : trace (C * D) = dotProduct z μ := by
    -- After passing to the common eigenbasis, the trace pairing becomes the diagonal dot product.
    exact common_eigenbasis_trace_eq_dotProduct C D b z μ
      (by
        intro i
        simpa [C] using hCb i)
      (by
        intro i
        simpa [D, μ] using hDb i)
  obtain ⟨SOrd, zOrd, hDiagCOrd, hDiagDOrd, hZOrdMultiset, hBlockAntitone⟩ :=
    ordered_reindexed_common_diagonalization C D b z μ yOrd hyOrd_antitone
      (by
        intro i
        simpa [D, μ] using hDb i)
      (by
        intro i
        simpa [C] using hCb i)
      hμMultiset
  have hSupportOrd :
      ∀ i j : Fin n, yOrd i ≠ yOrd j → (SOrd : Matrix (Fin n) (Fin n) ℝ) i j = 0 := by
    -- The theorem-order common diagonalizer keeps each column inside the matching `yOrd` fiber.
    simpa using ordered_common_diagonalizer_column_support_on_y_fiber yOrd yOrd SOrd hDiagDOrd
  have hZOrdMultisetX :
      Multiset.map zOrd Finset.univ.val = Multiset.map xOrd Finset.univ.val :=
    hZOrdMultiset.trans hZMultiset
  -- The remaining work is now purely the ordered-uniqueness step for `zOrd = xOrd`, followed by
  -- the theorem-coordinate transport through `σ₀` and the original `W` basis.
  let _ := hQ
  let _ := hPrefixCut
  let _ := hPrefixCommute
  let _ := hPrefixTrace
  let _ := hOrderedConjugateCommute
  let _ := hOrderedOffBlockZero
  let _ := hDiagC
  let _ := hDiagD
  let _ := hZMultiset
  let _ := hμMultiset
  let _ := hColumnSupport
  let _ := hTraceCommon
  let _ := SOrd
  let _ := zOrd
  let _ := hDiagCOrd
  let _ := hDiagDOrd
  let _ := hZOrdMultiset
  let _ := hBlockAntitone
  let _ := hSupportOrd
  let _ := hyOrd_antitone
  let _ := hQOrd_right
  have hPrefixTraceOrd :
      ∀ (m : Fin n) (hm : (m : ℕ) + 1 < n),
        yOrd m > yOrd ⟨m.1 + 1, hm⟩ →
          dotProduct zOrd (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0) =
            dotProduct xOrd (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0) := by
    intro m hm hgapY
    -- Compare the strict-prefix trace identity coming from the ordered common diagonalizer with
    -- the one transported directly from the Birkhoff equality case.
    calc
      dotProduct zOrd (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0)
        = trace (C * diagonal (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0)) := by
            symm
            exact ordered_reindexed_common_diagonalizer_prefix_trace
              C zOrd yOrd SOrd hDiagCOrd hyOrd_antitone hSupportOrd m hm hgapY
      _ = dotProduct xOrd (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0) := by
            calc
              trace (C * diagonal (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0))
                = trace (diagonal xOrd *
                    (QOrd * diagonal (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0) * QOrdᵀ)) := by
                      calc
                        trace (C * diagonal (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0))
                          = trace ((QOrdᵀ * diagonal xOrd) *
                              (QOrd * diagonal (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0))) := by
                                  simp [C, Matrix.mul_assoc]
                        _ = trace ((QOrd * diagonal (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0) *
                              QOrdᵀ) * diagonal xOrd) := by
                                  simpa [Matrix.mul_assoc] using
                                    (Matrix.trace_mul_cycle QOrdᵀ (diagonal xOrd)
                                      (QOrd * diagonal (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0)))
                        _ = trace (diagonal xOrd *
                              (QOrd * diagonal (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0) * QOrdᵀ)) := by
                                  rw [Matrix.trace_mul_comm]
              _ = dotProduct xOrd (fun i : Fin n => if i ≤ m then (1 : ℝ) else 0) :=
                    hPrefixTrace m hm hgapY
  have hzx : zOrd = xOrd :=
    ordered_reindexed_diagonal_eq_xOrd_of_prefix_traces
      xOrd yOrd zOrd hxOrd_antitone hyOrd_antitone hZOrdMultisetX hBlockAntitone hPrefixTraceOrd
  have hDiagCOrdX :
      C = (SOrd : Matrix (Fin n) (Fin n) ℝ) * diagonal xOrd * ((SOrd : Matrix (Fin n) (Fin n) ℝ)ᵀ) := by
    -- Rewrite the ordered common diagonalization using the now-identified `zOrd = xOrd`.
    simpa [hzx] using hDiagCOrd
  -- The final step is pure permutation transport from the ordered common diagonalizer back to the
  -- theorem-coordinate basis determined by `σ₀`, `W`, and the relative matrix identity `Q = Uᵀ W`.
  exact ordered_transport_common_diagonalization_to_theorem_coordinates
    X Y hX hY U W Q hQ hdiagX hdiagY σ₀ xOrd yOrd hX_reindex hY_reindex
    QOrd hQOrd_def SOrd (by simpa [C] using hDiagCOrdX) hDiagDOrd

/-- A common orthogonal diagonalization with the ordered eigenvalue lists
forces equality in Fan's inequality. -/
private lemma common_orthogonal_diagonalization_implies_fan_equality (X Y : symmetricMatrices n)
    (h : ∃ V : Matrix.orthogonalGroup (Fin n) ℝ,
      (X : Matrix (Fin n) (Fin n) ℝ) = (V : Matrix (Fin n) (Fin n) ℝ) * diagonal X.property.isHermitian.eigenvalues * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ ∧
        (Y : Matrix (Fin n) (Fin n) ℝ) = (V : Matrix (Fin n) (Fin n) ℝ) * diagonal Y.property.isHermitian.eigenvalues * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ) :
    trace ((X : Matrix (Fin n) (Fin n) ℝ) * (Y : Matrix (Fin n) (Fin n) ℝ)) =
      dotProduct X.property.isHermitian.eigenvalues Y.property.isHermitian.eigenvalues := by
  rcases h with ⟨V, hX, hY⟩
  have hV : ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ * (V : Matrix (Fin n) (Fin n) ℝ)) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (A := (V : Matrix (Fin n) (Fin n) ℝ)) (R := ℝ)).1 V.2
  -- Substitute the common diagonalization and cancel the orthogonal middle factor.
  conv_lhs => rw [hX, hY]
  rw [show (((V : Matrix (Fin n) (Fin n) ℝ) * diagonal X.property.isHermitian.eigenvalues * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ) *
      ((V : Matrix (Fin n) (Fin n) ℝ) * diagonal Y.property.isHermitian.eigenvalues * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ))
      = (V : Matrix (Fin n) (Fin n) ℝ) *
          (diagonal X.property.isHermitian.eigenvalues *
            diagonal Y.property.isHermitian.eigenvalues) *
          (V : Matrix (Fin n) (Fin n) ℝ)ᵀ by
        calc
          (((V : Matrix (Fin n) (Fin n) ℝ) * diagonal X.property.isHermitian.eigenvalues * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ) *
              ((V : Matrix (Fin n) (Fin n) ℝ) * diagonal Y.property.isHermitian.eigenvalues * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ))
            = (V : Matrix (Fin n) (Fin n) ℝ) * diagonal X.property.isHermitian.eigenvalues *
                (((V : Matrix (Fin n) (Fin n) ℝ)ᵀ * (V : Matrix (Fin n) (Fin n) ℝ)) * diagonal Y.property.isHermitian.eigenvalues) *
                (V : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
                  simp [mul_assoc]
          _ = (V : Matrix (Fin n) (Fin n) ℝ) *
                (diagonal X.property.isHermitian.eigenvalues *
                  diagonal Y.property.isHermitian.eigenvalues) *
                (V : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
                  simp [hV, mul_assoc]]
  rw [Matrix.trace_mul_cycle (V : Matrix (Fin n) (Fin n) ℝ)
    (diagonal X.property.isHermitian.eigenvalues * diagonal Y.property.isHermitian.eigenvalues)
    ((V : Matrix (Fin n) (Fin n) ℝ)ᵀ)]
  simp [hV, Matrix.trace_diagonal, dotProduct]

/-- Fan's inequality bounds the trace pairing of real symmetric matrices by the dot product
of their correspondingly indexed Hermitian eigenvalue lists. -/
theorem fan_inequality_trace_le_dotProduct_eigenvalues (X Y : symmetricMatrices n) :
    let hX := X.property.isHermitian
    let hY := Y.property.isHermitian
    trace ((X : Matrix (Fin n) (Fin n) ℝ) * (Y : Matrix (Fin n) (Fin n) ℝ)) ≤ dotProduct hX.eigenvalues hY.eigenvalues := by
  dsimp
  let hX : (X : Matrix (Fin n) (Fin n) ℝ).IsHermitian := X.property.isHermitian
  let hY : (Y : Matrix (Fin n) (Fin n) ℝ).IsHermitian := Y.property.isHermitian
  let U : Matrix.orthogonalGroup (Fin n) ℝ := hX.eigenvectorUnitary
  let W : Matrix.orthogonalGroup (Fin n) ℝ := hY.eigenvectorUnitary
  let Q : Matrix.orthogonalGroup (Fin n) ℝ := star U * W
  have hQ : ((Q : Matrix (Fin n) (Fin n) ℝ)) = (U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (W : Matrix (Fin n) (Fin n) ℝ) := by
    change star (U : Matrix (Fin n) (Fin n) ℝ) * (W : Matrix (Fin n) (Fin n) ℝ) = _
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hQt : ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ) = (W : Matrix (Fin n) (Fin n) ℝ)ᵀ * (U : Matrix (Fin n) (Fin n) ℝ) := by
    change ((star (U : Matrix (Fin n) (Fin n) ℝ) * (W : Matrix (Fin n) (Fin n) ℝ))ᵀ) = _
    rw [Matrix.transpose_mul]
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp
  have hdiagX : (X : Matrix (Fin n) (Fin n) ℝ) = (U : Matrix (Fin n) (Fin n) ℝ) * diagonal hX.eigenvalues * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    -- Use the Hermitian spectral theorem in real coordinates.
    simpa [hX, U, Unitary.conjStarAlgAut_apply, Matrix.conjTranspose_eq_transpose_of_trivial,
      Function.comp_apply, mul_assoc] using! hX.spectral_theorem
  have hdiagY : (Y : Matrix (Fin n) (Fin n) ℝ) = (W : Matrix (Fin n) (Fin n) ℝ) * diagonal hY.eigenvalues * (W : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
    -- The same diagonalization applies to `Y`.
    simpa [hY, W, Unitary.conjStarAlgAut_apply, Matrix.conjTranspose_eq_transpose_of_trivial,
      Function.comp_apply, mul_assoc] using! hY.spectral_theorem
  have htrace : trace ((X : Matrix (Fin n) (Fin n) ℝ) * (Y : Matrix (Fin n) (Fin n) ℝ)) =
      trace (diagonal hX.eigenvalues * (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal hY.eigenvalues * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)) := by
    -- Cycle the trace so that the orthogonal factors combine into `Q = Uᵀ W`.
    conv_lhs => rw [hdiagX, hdiagY]
    rw [show trace ((U : Matrix (Fin n) (Fin n) ℝ) * diagonal hX.eigenvalues * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ *
        ((W : Matrix (Fin n) (Fin n) ℝ) * diagonal hY.eigenvalues * (W : Matrix (Fin n) (Fin n) ℝ)ᵀ))
        = trace (((U : Matrix (Fin n) (Fin n) ℝ) * diagonal hX.eigenvalues) * ((U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (W : Matrix (Fin n) (Fin n) ℝ)) *
            (diagonal hY.eigenvalues * (W : Matrix (Fin n) (Fin n) ℝ)ᵀ)) by
          simp [mul_assoc]]
    rw [Matrix.trace_mul_cycle ((U : Matrix (Fin n) (Fin n) ℝ) * diagonal hX.eigenvalues) ((U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (W : Matrix (Fin n) (Fin n) ℝ))
      (diagonal hY.eigenvalues * (W : Matrix (Fin n) (Fin n) ℝ)ᵀ)]
    rw [show trace ((diagonal hY.eigenvalues * (W : Matrix (Fin n) (Fin n) ℝ)ᵀ) *
        ((U : Matrix (Fin n) (Fin n) ℝ) * diagonal hX.eigenvalues) * ((U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (W : Matrix (Fin n) (Fin n) ℝ)))
        = trace ((diagonal hY.eigenvalues * ((W : Matrix (Fin n) (Fin n) ℝ)ᵀ * (U : Matrix (Fin n) (Fin n) ℝ))) *
            (diagonal hX.eigenvalues * ((U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (W : Matrix (Fin n) (Fin n) ℝ)))) by
          simp [mul_assoc]]
    rw [Matrix.trace_mul_comm]
    simp [hQ, mul_assoc]
  calc
    trace ((X : Matrix (Fin n) (Fin n) ℝ) * (Y : Matrix (Fin n) (Fin n) ℝ))
      = trace (diagonal hX.eigenvalues * (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal hY.eigenvalues * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)) :=
          htrace
    _ = dotProduct hX.eigenvalues ((fun i j : Fin n => (Q i j)^2 : Matrix (Fin n) (Fin n) ℝ) *ᵥ hY.eigenvalues) :=
          orthogonal_trace_reduction hX.eigenvalues hY.eigenvalues Q
    _ ≤ dotProduct hX.eigenvalues hY.eigenvalues :=
          doubly_stochastic_dotProduct_le_of_monovary _ _ _
            (hermitian_eigenvalues_monovary hX hY)
            (orthogonal_entrywise_sq_mem_doubly_stochastic Q)

/-- Equality in Fan's inequality holds exactly when the two symmetric matrices admit a common
orthogonal diagonalization whose diagonal entries are their ordered eigenvalue lists. -/
theorem fan_inequality_trace_eq_iff_exists_orthogonal_diagonalization (X Y : symmetricMatrices n) :
    let hX := X.property.isHermitian
    let hY := Y.property.isHermitian
    trace ((X : Matrix (Fin n) (Fin n) ℝ) * (Y : Matrix (Fin n) (Fin n) ℝ)) = dotProduct hX.eigenvalues hY.eigenvalues ↔
      ∃ V : orthogonalGroup (Fin n) ℝ,
        (X : Matrix (Fin n) (Fin n) ℝ) = (V : Matrix (Fin n) (Fin n) ℝ) * diagonal hX.eigenvalues * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ ∧
          (Y : Matrix (Fin n) (Fin n) ℝ) = (V : Matrix (Fin n) (Fin n) ℝ) * diagonal hY.eigenvalues * (V : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  dsimp
  constructor
  · intro hEq
    let hX : (X : Matrix (Fin n) (Fin n) ℝ).IsHermitian := X.property.isHermitian
    let hY : (Y : Matrix (Fin n) (Fin n) ℝ).IsHermitian := Y.property.isHermitian
    let U : Matrix.orthogonalGroup (Fin n) ℝ := hX.eigenvectorUnitary
    let W : Matrix.orthogonalGroup (Fin n) ℝ := hY.eigenvectorUnitary
    let Q : Matrix.orthogonalGroup (Fin n) ℝ := star U * W
    let P : Matrix (Fin n) (Fin n) ℝ := fun i j : Fin n => (Q i j)^2
    have hQ : ((Q : Matrix (Fin n) (Fin n) ℝ)) = (U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (W : Matrix (Fin n) (Fin n) ℝ) := by
      change star (U : Matrix (Fin n) (Fin n) ℝ) * (W : Matrix (Fin n) (Fin n) ℝ) = _
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hdiagX : (X : Matrix (Fin n) (Fin n) ℝ) = (U : Matrix (Fin n) (Fin n) ℝ) * diagonal hX.eigenvalues * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
      -- Use the Hermitian spectral theorem in real coordinates.
      simpa [hX, U, Unitary.conjStarAlgAut_apply, Matrix.conjTranspose_eq_transpose_of_trivial,
        Function.comp_apply, mul_assoc] using! hX.spectral_theorem
    have hdiagY : (Y : Matrix (Fin n) (Fin n) ℝ) = (W : Matrix (Fin n) (Fin n) ℝ) * diagonal hY.eigenvalues * (W : Matrix (Fin n) (Fin n) ℝ)ᵀ := by
      -- The same diagonalization applies to `Y`.
      simpa [hY, W, Unitary.conjStarAlgAut_apply, Matrix.conjTranspose_eq_transpose_of_trivial,
        Function.comp_apply, mul_assoc] using! hY.spectral_theorem
    have htrace : trace ((X : Matrix (Fin n) (Fin n) ℝ) * (Y : Matrix (Fin n) (Fin n) ℝ)) =
        trace (diagonal hX.eigenvalues * (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal hY.eigenvalues * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)) := by
      -- Cycle the trace so the relative orthogonal matrix `Q = Uᵀ W` appears explicitly.
      conv_lhs => rw [hdiagX, hdiagY]
      rw [show trace ((U : Matrix (Fin n) (Fin n) ℝ) * diagonal hX.eigenvalues * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ *
          ((W : Matrix (Fin n) (Fin n) ℝ) * diagonal hY.eigenvalues * (W : Matrix (Fin n) (Fin n) ℝ)ᵀ))
          = trace (((U : Matrix (Fin n) (Fin n) ℝ) * diagonal hX.eigenvalues) * ((U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (W : Matrix (Fin n) (Fin n) ℝ)) *
              (diagonal hY.eigenvalues * (W : Matrix (Fin n) (Fin n) ℝ)ᵀ)) by
            simp [mul_assoc]]
      rw [Matrix.trace_mul_cycle ((U : Matrix (Fin n) (Fin n) ℝ) * diagonal hX.eigenvalues) ((U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (W : Matrix (Fin n) (Fin n) ℝ))
        (diagonal hY.eigenvalues * (W : Matrix (Fin n) (Fin n) ℝ)ᵀ)]
      rw [show trace ((diagonal hY.eigenvalues * (W : Matrix (Fin n) (Fin n) ℝ)ᵀ) *
          ((U : Matrix (Fin n) (Fin n) ℝ) * diagonal hX.eigenvalues) * ((U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (W : Matrix (Fin n) (Fin n) ℝ)))
          = trace ((diagonal hY.eigenvalues * ((W : Matrix (Fin n) (Fin n) ℝ)ᵀ * (U : Matrix (Fin n) (Fin n) ℝ))) *
              (diagonal hX.eigenvalues * ((U : Matrix (Fin n) (Fin n) ℝ)ᵀ * (W : Matrix (Fin n) (Fin n) ℝ)))) by
            simp [mul_assoc]]
      rw [Matrix.trace_mul_comm]
      simp [hQ, mul_assoc]
    have hP_ds : P ∈ doublyStochastic ℝ (Fin n) := by
      -- The squared orthogonal entries form the doubly stochastic matrix from the proof.
      simpa [P] using! orthogonal_entrywise_sq_mem_doubly_stochastic Q
    obtain ⟨w, hw_nonneg, hw_sum, hwP⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hP_ds
    have hEqP : dotProduct hX.eigenvalues (P *ᵥ hY.eigenvalues) =
        dotProduct hX.eigenvalues hY.eigenvalues := by
      -- Rewrite the trace equality into the doubly stochastic pairing equality.
      calc
        dotProduct hX.eigenvalues (P *ᵥ hY.eigenvalues)
          = trace (diagonal hX.eigenvalues * (Q : Matrix (Fin n) (Fin n) ℝ) * diagonal hY.eigenvalues * ((Q : Matrix (Fin n) (Fin n) ℝ)ᵀ)) := by
              simpa [P] using (orthogonal_trace_reduction hX.eigenvalues hY.eigenvalues Q).symm
        _ = trace ((X : Matrix (Fin n) (Fin n) ℝ) * (Y : Matrix (Fin n) (Fin n) ℝ)) := by rw [htrace]
        _ = dotProduct hX.eigenvalues hY.eigenvalues := hEq
    have hEqBirkhoff :
        dotProduct hX.eigenvalues
          (((∑ σ, w σ • σ.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ hY.eigenvalues) =
            dotProduct hX.eigenvalues hY.eigenvalues := by
      -- Substitute the Birkhoff decomposition of the squared-entry matrix.
      simpa [P, hwP] using hEqP
    have hPermMonovary :
        ∀ σ, 0 < w σ → Monovary hX.eigenvalues (hY.eigenvalues ∘ σ) := by
      -- Equality forces every positive-weight permutation to be a rearrangement equality case.
      exact fan_equality_implies_positive_weight_perm_monovary
        hX.eigenvalues hY.eigenvalues w hw_nonneg hw_sum
        (hermitian_eigenvalues_monovary hX hY) hEqBirkhoff
    let xOrd : Fin n → ℝ := symmetricMatrices.orderedEigenvalues (⟨(X : Matrix (Fin n) (Fin n) ℝ), hX.isSelfAdjoint⟩ : symmetricMatrices n)
    let yOrd : Fin n → ℝ := symmetricMatrices.orderedEigenvalues (⟨(Y : Matrix (Fin n) (Fin n) ℝ), hY.isSelfAdjoint⟩ : symmetricMatrices n)
    have hxOrd_antitone : Antitone xOrd := symmetricMatrices.orderedEigenvalues_antitone (⟨_, hX.isSelfAdjoint⟩ : symmetricMatrices n)
    have hyOrd_antitone : Antitone yOrd := symmetricMatrices.orderedEigenvalues_antitone (⟨_, hY.isSelfAdjoint⟩ : symmetricMatrices n)
    let σ₀ := Matrix.eigenvaluePermutation n
    have hX_reindex : hX.eigenvalues = xOrd ∘ σ₀ := hX.eigenvalues_eq_ordered_comp_perm
    have hY_reindex : hY.eigenvalues = yOrd ∘ σ₀ := hY.eigenvalues_eq_ordered_comp_perm
    -- Route correction: the strict-cut API must run on the ordered coordinates `xOrd` and `yOrd`,
    -- not directly on mathlib's arbitrary `eigenvalues` indexing from the theorem statement.
    let wOrd : Equiv.Perm (Fin n) → ℝ := fun π ↦ w (σ₀.symm.permCongr π)
    have hw_nonnegOrd : ∀ π, 0 ≤ wOrd π := by
      intro π
      exact hw_nonneg (σ₀.symm.permCongr π)
    have hw_sumOrd : ∑ π, wOrd π = 1 := by
      -- Reindex the Birkhoff weights by conjugation into the ordered coordinate basis.
      simpa [wOrd] using (Equiv.sum_comp (σ₀.symm.permCongr) w).trans hw_sum
    have hPermMonovaryOrd :
        ∀ π, 0 < wOrd π → Monovary xOrd (yOrd ∘ π) := by
      intro π hπ
      -- Transport the positive-weight rearrangement equality cases through the fixed reindexing.
      exact fan_equality_implies_positive_weight_perm_monovary_ordered
        hX hY w σ₀ hX_reindex hY_reindex hPermMonovary π hπ
    have hxyOrd : Monovary xOrd yOrd := hxOrd_antitone.monovary hyOrd_antitone
    have hIndicatorEqOrd :
        ∀ (m : Fin n) (hm : (m : ℕ) + 1 < n),
          yOrd m > yOrd ⟨m.1 + 1, hm⟩ →
            dotProduct xOrd
                (((∑ π, wOrd π • π.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ
                  (fun i => if i ≤ m then (1 : ℝ) else 0)) =
              dotProduct xOrd (fun i => if i ≤ m then (1 : ℝ) else 0) := by
      intro m hm hgap
      -- The strict-cut equality characterization now holds entirely in the ordered coordinates.
      exact strict_y_cut_prefix_indicator_equality wOrd hw_nonnegOrd hw_sumOrd
        hxyOrd hPermMonovaryOrd hyOrd_antitone m hm hgap
    have hZeroPatternOrd :
        ∀ (m r : Fin n) (hm : (m : ℕ) + 1 < n) (hr : (r : ℕ) + 1 < n),
          yOrd m > yOrd ⟨m.1 + 1, hm⟩ →
            xOrd r > xOrd ⟨r.1 + 1, hr⟩ →
              ((m ≤ r → ∀ ⦃i j : Fin n⦄, r < i → j ≤ m →
                  (((∑ π, wOrd π • π.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j) = 0) ∧
                (r < m → ∀ ⦃i j : Fin n⦄, i ≤ r → m < j →
                  (((∑ π, wOrd π • π.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) i j) = 0)) := by
      intro m r hm hr hgapY hgapX
      -- Route correction: the equality support is now upgraded directly to the split one-sided
      -- ordered zero pattern from the positive-weight permutation geometry.
      exact ordered_strict_cut_birkhoff_zero_pattern hxOrd_antitone hyOrd_antitone
        wOrd hw_nonnegOrd hPermMonovaryOrd m hm hgapY r hr hgapX
    let QOrd : Matrix (Fin n) (Fin n) ℝ := Matrix.reindex σ₀ σ₀ (Q : Matrix (Fin n) (Fin n) ℝ)
    have hQOrd_left : QOrd * QOrdᵀ = 1 := by
      -- Reindexing the relative orthogonal matrix preserves `QOrd QOrdᵀ = 1`.
      simpa [QOrd] using ordered_relative_orthogonal_left Q σ₀
    have hQOrd_right : QOrdᵀ * QOrd = 1 := by
      -- The companion orthogonality identity survives the same reindexing.
      simpa [QOrd] using ordered_relative_orthogonal_right Q σ₀
    have hPOrd :
        ((∑ π, wOrd π • π.permMatrix ℝ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = fun i j => (QOrd i j)^2 := by
      -- Route correction: the transported zero-pattern statements now land on the actual ordered
      -- relative orthogonal matrix rather than only on an abstract conjugated Birkhoff sum.
      simpa [QOrd, Matrix.reindex_apply] using!
        ordered_birkhoff_matrix_eq_orthostochastic_conjugate Q w σ₀ hwP
    -- Route correction: the last step is now isolated as an ordered common-diagonalization
    -- problem. The Birkhoff transport is finished; what remains is the projector/block argument.
    exact ordered_fan_equality_common_diagonalization X Y hX hY U W Q hQ
      hdiagX hdiagY σ₀ wOrd xOrd yOrd hX_reindex hY_reindex
      hxOrd_antitone hyOrd_antitone hIndicatorEqOrd hZeroPatternOrd
      QOrd rfl hQOrd_left hQOrd_right hPOrd
  · intro hDiag
    -- Substituting a common orthogonal diagonalization reduces the trace to the diagonal pairing.
    exact common_orthogonal_diagonalization_implies_fan_equality X Y hDiag

end

end
