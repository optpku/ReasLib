/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import ReasLib.Analysis.Matrix.Frobenius
public import ReasLib.LinearAlgebra.Matrix.NonnegProjection
public import ReasLib.Optimization.Proximal.Operators.MatrixHardThresholding
public import ReasLib.Optimization.Proximal.WithTop
import ReasLib.Order.Minimizer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Projection onto nonnegative sparse matrices

The proximal set of the sum of the nonnegativity and sparsity indicators
consists of the nearest feasible matrices in Frobenius distance. It is
computed by projecting the input entrywise onto the nonnegative ray and then
hard thresholding with the given sparsity budget, retaining every minimizer
when entries tie. A nonnegative real budget is replaced by its natural floor.
-/

public section

open scoped Matrix.Norms.Frobenius

universe u v

namespace Matrix

variable {row : Type u} {col : Type v} [Fintype row] [Fintype col]

/-- At parameter `1`, the proximal set of the sum of the two indicators
consists of all nonnegative matrices with at most `s` nonzero entries that minimize the
Frobenius loss to `U` over that feasible set. -/
theorem proxNonnegSparse_eq_argmin (s : ℕ) (U : Matrix row col ℝ) :
    let cone : Set (Matrix row col ℝ) := (Set.Ici (0 : ℝ)).matrix
    let sparse : Set (Matrix row col ℝ) := Matrix.sparseMatrices s
    let feasible := cone ∩ sparse
    Moreau.prox (fun X ↦ cone.indicatorTop X + sparse.indicatorTop X) 1 U =
      {X | X ∈ feasible ∧ IsMinOn (fun Y ↦ Matrix.frobeniusLoss Y U) feasible X} := by
  intro cone sparse feasible
  -- Zero supplies a finite competitor at every sparsity budget.
  have zeroSparse : (0 : Matrix row col ℝ) ∈ sparse := by
    refine mem_sparseMatrices_iff.mpr ?_
    calc
      hammingNorm (fun ij : row × col ↦ (0 : Matrix row col ℝ) ij.1 ij.2) = 0 :=
        hammingNorm_zero
      _ ≤ s := Nat.zero_le s
  have zeroFeasible : (0 : Matrix row col ℝ) ∈ feasible :=
    ⟨Set.mem_matrix.mpr (fun _ _ ↦ Set.mem_Ici.mpr (le_refl 0)), zeroSparse⟩
  simpa only [frobeniusLoss] using
    Moreau.prox_indicatorTop_add_eq_argmin cone sparse 1 U ⟨0, zeroFeasible⟩

/-- Zeroing entries whose product with the center is nonpositive
decreases the loss by at least the loss between the original and modified matrices. -/
private lemma frobeniusLoss_add_dist_le_of_entrywise_zeroing (A X Y : Matrix row col ℝ)
    (h : ∀ i j, Y i j = X i j ∨ (Y i j = 0 ∧ X i j * A i j ≤ 0)) :
    frobeniusLoss Y A + frobeniusLoss X Y ≤ frobeniusLoss X A := by
  -- Sum the scalar loss comparisons for kept and zeroed entries.
  have halfNonneg : 0 ≤ (1 / 2 : ℝ) := by norm_num
  simp only [frobeniusLoss_eq_sum, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_) halfNonneg
  rcases h i j with heq | ⟨hzero, hprod⟩
  · simp [heq]
  · rw [hzero]
    nlinarith only [hprod]

/-- When `X` vanishes at the negative entries of `U`, projection
of the center changes the Frobenius loss by a constant independent of `X`. -/
private lemma frobeniusLoss_eq_projNonneg_add (U X : Matrix row col ℝ)
    (h : ∀ i j, U i j < 0 → X i j = 0) :
    frobeniusLoss X U = frobeniusLoss X U.projNonneg + frobeniusLoss U.projNonneg U := by
  -- At each entry, either the center is unchanged or both `X` and the projected center vanish.
  simp only [frobeniusLoss_eq_sum, ← mul_add, ← Finset.sum_add_distrib]
  refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hU : 0 ≤ U i j
  · simp [projNonneg_apply, max_eq_right hU]
  · have hNeg := lt_of_not_ge hU
    simp [projNonneg_apply, max_eq_left hNeg.le, h i j hNeg]

/-- Retain an entry of `X` only when both that entry and the
corresponding entry of the center `U` are nonnegative. -/
private noncomputable def nonnegSupportRestriction (U X : Matrix row col ℝ) :
    Matrix row col ℝ :=
  fun i j ↦ if 0 ≤ U i j ∧ 0 ≤ X i j then X i j else 0

/-- The sign restriction preserves the bound on the number of nonzero entries. -/
private lemma nonnegSupportRestriction_sparse {s : ℕ} {U X : Matrix row col ℝ}
    (hX : X ∈ sparseMatrices s) : nonnegSupportRestriction U X ∈ sparseMatrices s := by
  -- Apply the Hamming bound to the zero-preserving map on each entry.
  rw [mem_sparseMatrices_iff] at hX ⊢
  refine le_trans (hammingNorm_comp_le_hammingNorm
    (fun ij : row × col ↦ fun x : ℝ ↦ if 0 ≤ U ij.1 ij.2 ∧ 0 ≤ x then x else 0) ?_) hX
  intro ij
  simp only [ite_self]

omit [Fintype row] [Fintype col] in
/-- The sign restriction has nonnegative entries. -/
private lemma nonnegSupportRestriction_nonneg (U X : Matrix row col ℝ) :
    nonnegSupportRestriction U X ∈ (Set.Ici (0 : ℝ)).matrix := by
  -- A retained entry passes the nonnegativity test; every other entry is zero.
  refine Set.mem_matrix.mpr fun i j ↦ Set.mem_Ici.mpr ?_
  by_cases h : 0 ≤ U i j ∧ 0 ≤ X i j
  · simpa only [nonnegSupportRestriction, ite_eq_left h] using h.2
  · simp only [nonnegSupportRestriction, ite_eq_right h, le_refl]

omit [Fintype row] [Fintype col] in
/-- The sign restriction vanishes wherever the center is negative. -/
private lemma nonnegSupportRestriction_eq_zero (U X : Matrix row col ℝ)
    (i : row) (j : col) (hU : U i j < 0) : nonnegSupportRestriction U X i j = 0 := by
  -- The first sign test fails at a negative entry of the center.
  have h : ¬ (0 ≤ U i j ∧ 0 ≤ X i j) := fun h ↦ hU.not_ge h.1
  simp only [nonnegSupportRestriction, ite_eq_right h]

/-- The sign restriction improves the loss to `U` on
nonnegative matrices by at least the loss between the input and its restriction. -/
private lemma frobeniusLoss_nonnegSupportRestriction_add_le (U X : Matrix row col ℝ)
    (hX : X ∈ (Set.Ici (0 : ℝ)).matrix) :
    frobeniusLoss (nonnegSupportRestriction U X) U +
      frobeniusLoss X (nonnegSupportRestriction U X) ≤ frobeniusLoss X U := by
  -- A nonnegative input can be zeroed only at a negative entry of the center.
  refine frobeniusLoss_add_dist_le_of_entrywise_zeroing U X _ fun i j ↦ ?_
  have hEntry := Set.mem_Ici.mp (Set.mem_matrix.mp hX i j)
  by_cases hU : 0 ≤ U i j
  · exact Or.inl (ite_eq_left ⟨hU, hEntry⟩)
  · have hNeg := lt_of_not_ge hU
    exact Or.inr ⟨nonnegSupportRestriction_eq_zero U X i j hNeg,
      mul_nonpos_of_nonneg_of_nonpos hEntry hNeg.le⟩

/-- The sign restriction improves the loss to the projected
center by at least the loss between the input and its restriction. -/
private lemma frobeniusLoss_projNonnegSupportRestriction_add_le (U X : Matrix row col ℝ) :
    frobeniusLoss (nonnegSupportRestriction U X) U.projNonneg +
      frobeniusLoss X (nonnegSupportRestriction U X) ≤ frobeniusLoss X U.projNonneg := by
  -- At a zeroed entry, the projected center is zero or the input is negative.
  refine frobeniusLoss_add_dist_le_of_entrywise_zeroing U.projNonneg X _ fun i j ↦ ?_
  by_cases h : 0 ≤ U i j ∧ 0 ≤ X i j
  · exact Or.inl (ite_eq_left h)
  · refine Or.inr ⟨ite_eq_right h, ?_⟩
    by_cases hU : 0 ≤ U i j
    · have hX : X i j ≤ 0 := (lt_of_not_ge fun hx ↦ h ⟨hU, hx⟩).le
      rw [projNonneg_apply, max_eq_right hU]
      exact mul_nonpos_of_nonpos_of_nonneg hX hU
    · rw [projNonneg_apply, max_eq_left (lt_of_not_ge hU).le, mul_zero]

/-- An improvement by a squared-distance gap is strict unless
the two candidates coincide. -/
private lemma eq_or_frobeniusLoss_lt_of_gap {A X Y : Matrix row col ℝ}
    (h : frobeniusLoss Y A + frobeniusLoss X Y ≤ frobeniusLoss X A) :
    X = Y ∨ frobeniusLoss Y A < frobeniusLoss X A := by
  -- Different candidates have a strictly positive distance loss.
  by_cases hEq : X = Y
  · exact Or.inl hEq
  · have hPos := lt_of_le_of_ne (frobeniusLoss_nonneg X Y)
      (Ne.symm (mt (frobeniusLoss_eq_zero_iff X Y).mp hEq))
    exact Or.inr ((lt_add_of_pos_right _ hPos).trans_le h)

/-- Hard thresholding minimizes `frobeniusLoss` on `sparseMatrices`. -/
private lemma mem_hardThresholding_frobeniusLoss_iff (s : ℕ) (U X : Matrix row col ℝ) :
    X ∈ hardThresholding s U ↔ X ∈ sparseMatrices s ∧
      IsMinOn (fun Y ↦ frobeniusLoss Y U) (sparseMatrices s) X := by
  -- Reverse the norm difference and cancel the positive factor in pairwise comparisons.
  have halfPos : 0 < (1 / 2 : ℝ) := by norm_num
  have loss (Y : Matrix row col ℝ) : frobeniusLoss Y U = (1 / 2 : ℝ) * ‖U - Y‖ ^ 2 := by
    rw [frobeniusLoss, norm_sub_rev Y U]
  simp only [mem_hardThresholding_iff, isMinOn_iff, loss, mul_le_mul_iff_right₀ halfPos]

/-- The Frobenius-loss minimizers among nonnegative matrices with at most `s` nonzero
entries are exactly the hard thresholdings of `U.projNonneg`, with all ties retained. -/
theorem argminNonnegSparse_eq_hardThresholding (s : ℕ) (U : Matrix row col ℝ) :
    let cone : Set (Matrix row col ℝ) := (Set.Ici (0 : ℝ)).matrix
    let sparse : Set (Matrix row col ℝ) := Matrix.sparseMatrices s
    let feasible := cone ∩ sparse
    {X | X ∈ feasible ∧ IsMinOn (fun Y ↦ Matrix.frobeniusLoss Y U) feasible X} =
      Matrix.hardThresholding s U.projNonneg := by
  intro cone sparse feasible
  -- Both objectives favor the same sign restriction, where they differ by a constant.
  let R := nonnegSupportRestriction U
  have hSubset : feasible ⊆ sparse := Set.inter_subset_right
  ext X
  rw [Set.mem_ofPred_eq, mem_hardThresholding_frobeniusLoss_iff]
  refine isMinOn_iff_of_commonRestriction (fun Y ↦ frobeniusLoss Y U)
    (fun Y ↦ frobeniusLoss Y U.projNonneg) R (frobeniusLoss U.projNonneg U) hSubset ?_ ?_ ?_ ?_ X
  · exact fun Y hY ↦ ⟨nonnegSupportRestriction_nonneg U Y, nonnegSupportRestriction_sparse hY⟩
  · exact fun Y hY ↦ eq_or_frobeniusLoss_lt_of_gap
      (frobeniusLoss_nonnegSupportRestriction_add_le U Y hY.1)
  · exact fun Y _ ↦ eq_or_frobeniusLoss_lt_of_gap
      (frobeniusLoss_projNonnegSupportRestriction_add_le U Y)
  · exact fun Y ↦ frobeniusLoss_eq_projNonneg_add U (R Y) (nonnegSupportRestriction_eq_zero U Y)

/-- A nonnegative real bound on the Hamming count defines the same matrix set as
its natural floor. -/
private lemma hammingBoundEqSparseSetFloor (bound : ℝ) (hbound : 0 ≤ bound) :
    {X : Matrix row col ℝ | (hammingNorm (fun ij : row × col ↦ X ij.1 ij.2) : ℝ) ≤ bound} =
      Matrix.sparseMatrices (Nat.floor bound) := by
  ext X
  simp only [Set.mem_ofPred_eq, Matrix.mem_sparseMatrices_iff, Nat.le_floor_iff hbound]

/-- At a positive proximal parameter, the sum of the nonnegativity and sparsity
indicators has proximal set equal to the full hard-thresholding set of the
entrywise nonnegative projection of `U` at the natural floor of the
nonnegative real sparsity bound. -/
theorem proxNonnegSparse_eq_hardThreshold
    (sparsityBound : ℝ) (hSparsityBound : 0 ≤ sparsityBound)
    (U : Matrix row col ℝ) (t : ℝ) (ht : 0 < t) :
    let cone : Set (Matrix row col ℝ) := (Set.Ici (0 : ℝ)).matrix
    let sparse : Set (Matrix row col ℝ) :=
      {X | (hammingNorm (fun ij : row × col ↦ X ij.1 ij.2) : ℝ) ≤ sparsityBound}
    Moreau.prox (fun X ↦ cone.indicatorTop X + sparse.indicatorTop X) t U =
      Matrix.hardThresholding (Nat.floor sparsityBound) U.projNonneg := by
  dsimp only
  rw [hammingBoundEqSparseSetFloor sparsityBound hSparsityBound,
    Moreau.prox_indicatorTop_add_eq_at_one _ _ U ht]
  exact (proxNonnegSparse_eq_argmin (Nat.floor sparsityBound) U).trans
    (argminNonnegSparse_eq_hardThresholding (Nat.floor sparsityBound) U)

end Matrix
