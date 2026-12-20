/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum.Basic
public import ReasLib.Analysis.Matrix.TotalVariation

/-!
# Diagonal decomposition of isotropic total variation

The isotropic total variation of a real rectangular array sums a local variation term
over its sites. Grouping sites by the integer offset `j - i` gives a sum over diagonals.
Grouping those offsets by their residue modulo three gives three diagonal components
whose sum is the original total variation.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 12.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

section

variable {m n : ℕ}


namespace IsotropicTwoDimensionalTotalVariation

/-- The diagonal offset `j - i` of a matrix index `(i, j)`, using zero-based indices. -/
private def diagonalOffset (ij : (Fin m × Fin n)) : ℤ :=
  (ij.2 : ℤ) - ij.1

/-- The finite set of matrix indices on the diagonal with integer offset `k = j - i`. -/
@[no_expose] def D (m n : ℕ) (k : ℤ) : Finset (Fin m × Fin n) :=
  (Finset.univ : Finset (Fin m × Fin n)).filter fun ij ↦ diagonalOffset ij = k

/-- Membership in a diagonal fiber is equivalent to its column-minus-row offset equation. -/
@[simp] theorem mem_D (k : ℤ) (ij : Fin m × Fin n) :
    ij ∈ D m n k ↔ (ij.2 : ℤ) - (ij.1 : ℤ) = k := by
  unfold D
  exact Finset.mem_filter_univ (p := fun a => diagonalOffset a = k) ij

/-- The block of diagonal offsets in the inclusive interval `[1 - m, n - 1]`
congruent to the representative `i : Fin 3` modulo `3`. -/
def K (m n : ℕ) (i : Fin 3) : Finset ℤ :=
  (Finset.Icc (1 - (m : ℤ)) ((n : ℤ) - 1)).filter fun k ↦
    k ≡ (i : ℤ) [ZMOD 3]

/-- Membership in a residue block requires both the diagonal-offset bounds and congruence. -/
@[simp] theorem mem_K (i : Fin 3) (k : ℤ) :
    k ∈ K m n i ↔
      k ∈ Finset.Icc (1 - (m : ℤ)) ((n : ℤ) - 1) ∧ k ≡ (i : ℤ) [ZMOD 3] := by
  simp only [K, Finset.mem_filter]

/-- The sum of isotropic total-variation site terms over all diagonals whose offsets
belong to the residue block `K m n i`. -/
def isotropic_diagonal_component (m n : ℕ) (i : Fin 3)
    (x : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (K m n i).sum fun k ↦
    (D m n k).sum fun ij ↦
      isotropic_two_dimensional_total_variation_site_term x ij

/-- Each isotropic diagonal component expands into the double sum over diagonal offsets
in its residue block and the matrix indices on each diagonal. -/
@[simp] theorem isotropic_diagonal_component_def
    (i : Fin 3) (x : Matrix (Fin m) (Fin n) ℝ) :
    isotropic_diagonal_component m n i x =
      (K m n i).sum fun k ↦
        (D m n k).sum fun ij ↦
          isotropic_two_dimensional_total_variation_site_term x ij := by
  -- The component is definitionally the displayed double sum.
  rfl

/-- The integer representative of `i : Fin 3` is unchanged by reduction modulo `3`. -/
private lemma fin_cast_emod_three (i : Fin 3) : ((i : ℤ) % 3) = i := by
  -- There are only three residues, so direct case analysis closes the modulo computation.
  fin_cases i <;> norm_num

/-- Every matrix index has diagonal offset in the inclusive interval `[1 - m, n - 1]`. -/
private lemma diagonalOffset_mem_Icc (ij : (Fin m × Fin n)) :
    diagonalOffset ij ∈ Finset.Icc (1 - (m : ℤ)) ((n : ℤ) - 1) := by
  -- The bounds come from `0 ≤ i < m` and `0 ≤ j < n` for a matrix index `(i, j)`.
  rw [Finset.mem_Icc]
  have hi_nonneg : (0 : ℤ) ≤ (ij.1 : ℤ) := by
    exact_mod_cast Nat.zero_le ij.1.1
  have hj_nonneg : (0 : ℤ) ≤ (ij.2 : ℤ) := by
    exact_mod_cast Nat.zero_le ij.2.1
  have hi_lt : (ij.1 : ℤ) < (m : ℤ) := by
    exact_mod_cast ij.1.is_lt
  have hj_lt : (ij.2 : ℤ) < (n : ℤ) := by
    exact_mod_cast ij.2.is_lt
  have hi_le : (ij.1 : ℤ) ≤ (m : ℤ) - 1 := by
    omega
  have hj_le : (ij.2 : ℤ) ≤ (n : ℤ) - 1 := by
    omega
  constructor
  · have h_lower : 1 - (m : ℤ) ≤ (ij.2 : ℤ) - ij.1 := by
      omega
    simpa [diagonalOffset] using h_lower
  · have h_upper : (ij.2 : ℤ) - ij.1 ≤ (n : ℤ) - 1 := by
      omega
    simpa [diagonalOffset] using h_upper

/-- A finite sum of matrix-indexed values in an additive commutative monoid can be
regrouped by the diagonal offset `j - i`. -/
theorem sum_pixels_by_diagonal_offset {A : Type*} [AddCommMonoid A]
    (F : Fin m × Fin n → A) :
    (Finset.univ : Finset (Fin m × Fin n)).sum F =
      (Finset.Icc (1 - (m : ℤ)) ((n : ℤ) - 1)).sum fun k ↦
        (D m n k).sum F := by
  -- Each pixel contributes exactly once, namely on the summand indexed by its own diagonal
  -- offset.
  calc
    (Finset.univ : Finset (Fin m × Fin n)).sum F =
        (Finset.univ : Finset (Fin m × Fin n)).sum fun ij ↦
          (Finset.Icc (1 - (m : ℤ)) ((n : ℤ) - 1)).sum fun k ↦
            if diagonalOffset ij = k then F ij else 0 := by
          refine Finset.sum_congr rfl ?_
          intro ij hij
          simpa [eq_comm] using
            (Finset.sum_ite_eq_of_mem
              (s := Finset.Icc (1 - (m : ℤ)) ((n : ℤ) - 1))
              (a := diagonalOffset ij)
              (b := fun _ : ℤ ↦ F ij)
              (diagonalOffset_mem_Icc (m := m) (n := n) ij))
    _ =
        (Finset.Icc (1 - (m : ℤ)) ((n : ℤ) - 1)).sum fun k ↦
          (Finset.univ : Finset (Fin m × Fin n)).sum fun ij ↦
            if diagonalOffset ij = k then F ij else 0 := by
          rw [Finset.sum_comm]
    _ =
        (Finset.Icc (1 - (m : ℤ)) ((n : ℤ) - 1)).sum fun k ↦
          (D m n k).sum F := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          -- Repackage the indicator sum as the sum over the filtered diagonal fiber `D m n k`.
          symm
          simpa [D] using
            (Finset.sum_filter
              (s := (Finset.univ : Finset (Fin m × Fin n)))
              (p := fun ij ↦ diagonalOffset ij = k)
              (f := F))

/-- The residue block consists of the diagonal offsets whose remainder modulo `3`
equals the representative `i : Fin 3`. -/
private lemma K_eq_filter_emod (i : Fin 3) :
    K m n i = (Finset.Icc (1 - (m : ℤ)) ((n : ℤ) - 1)).filter fun k ↦ k % 3 = (i : ℤ) := by
  -- `Int.ModEq` is definitionally equality of remainders, and `i : Fin 3` is already reduced.
  ext k
  simp [K, Int.ModEq, fin_cast_emod_three]

/-- Every integer remainder modulo `3` lies in the inclusive interval `[0, 2]`. -/
private lemma emod_three_mem_Icc (k : ℤ) : k % 3 ∈ Finset.Icc (0 : ℤ) 2 := by
  -- Integer remainders modulo a positive modulus are nonnegative and strictly below the modulus.
  rw [Finset.mem_Icc]
  have h_nonneg : (0 : ℤ) ≤ k % 3 := Int.emod_nonneg _ (by norm_num)
  have h_lt : k % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
  constructor <;> omega

/-- A sum over the diagonal-offset interval with values in an additive commutative monoid
splits into the sums over its three residue blocks modulo `3`. -/
theorem sum_diagonal_offsets_by_residue_class {A : Type*} [AddCommMonoid A]
    (F : ℤ → A) :
    (Finset.Icc (1 - (m : ℤ)) ((n : ℤ) - 1)).sum F =
      (Finset.univ : Finset (Fin 3)).sum fun i ↦
        (K m n i).sum F := by
  -- Each diagonal offset contributes on exactly one residue class modulo `3`.
  calc
    (Finset.Icc (1 - (m : ℤ)) ((n : ℤ) - 1)).sum F =
        (Finset.Icc (1 - (m : ℤ)) ((n : ℤ) - 1)).sum fun k ↦
          (Finset.univ : Finset (Fin 3)).sum fun i ↦
            if k % 3 = (i : ℤ) then F k else 0 := by
          refine Finset.sum_congr rfl ?_
          intro k hk
          rw [Fin.sum_univ_three]
          have hk_cases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by
            have hk_mem := emod_three_mem_Icc k
            rw [Finset.mem_Icc] at hk_mem
            omega
          rcases hk_cases with hk0 | hk1 | hk2
          · simp [hk0]
          · simp [hk1]
          · simp [hk2]
    _ =
        (Finset.univ : Finset (Fin 3)).sum fun i ↦
          (Finset.Icc (1 - (m : ℤ)) ((n : ℤ) - 1)).sum fun k ↦
            if k % 3 = (i : ℤ) then F k else 0 := by
          rw [Finset.sum_comm]
    _ =
        (Finset.univ : Finset (Fin 3)).sum fun i ↦
          (K m n i).sum F := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          -- Replace the indicator sum with the filtered block `K m n i`.
          rw [K_eq_filter_emod]
          symm
          simpa using
            (Finset.sum_filter
              (s := Finset.Icc (1 - (m : ℤ)) ((n : ℤ) - 1))
              (p := fun k ↦ k % 3 = (i : ℤ))
              (f := F))

end IsotropicTwoDimensionalTotalVariation

open IsotropicTwoDimensionalTotalVariation

/-- The isotropic total variation of a real matrix is the finite sum of its three
diagonal components. -/
theorem isotropic_two_dimensional_total_variation_eq_sum_diagonal_components
    (x : Matrix (Fin m) (Fin n) ℝ) :
    isotropic_two_dimensional_total_variation x = ∑ i : Fin 3, isotropic_diagonal_component m n i x := by
  -- First regroup sites by diagonal offset, then offsets by their residue modulo `3`.
  calc
    isotropic_two_dimensional_total_variation x =
        ∑ ij : (Fin m × Fin n), isotropic_two_dimensional_total_variation_site_term x ij := by
          simp
    _ =
        (Finset.Icc (1 - (m : ℤ)) ((n : ℤ) - 1)).sum fun k ↦
          (D m n k).sum fun ij ↦
            isotropic_two_dimensional_total_variation_site_term x ij := by
          simpa using
            sum_pixels_by_diagonal_offset
              (m := m) (n := n)
              (F := fun ij ↦ isotropic_two_dimensional_total_variation_site_term x ij)
    _ =
        ∑ i : Fin 3,
          (K m n i).sum fun k ↦
            (D m n k).sum fun ij ↦
              isotropic_two_dimensional_total_variation_site_term x ij := by
          simpa using
            sum_diagonal_offsets_by_residue_class
              (m := m) (n := n)
              (F := fun k ↦
                (D m n k).sum fun ij ↦
                  isotropic_two_dimensional_total_variation_site_term x ij)
    _ = ∑ i : Fin 3, isotropic_diagonal_component m n i x := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          symm
          exact isotropic_diagonal_component_def (m := m) (n := n) i x

namespace IsotropicTwoDimensionalTotalVariation

/-- The isotropic total variation of a real matrix is the ordered sum of its diagonal
components indexed by `0`, `1`, and `2`. -/
theorem eq_sum_three_diagonal_components
    (x : Matrix (Fin m) (Fin n) ℝ) :
    isotropic_two_dimensional_total_variation x = isotropic_diagonal_component m n 0 x + isotropic_diagonal_component m n 1 x + isotropic_diagonal_component m n 2 x := by
  -- Expand the `Fin 3` index set into the three residue-class components.
  calc
    isotropic_two_dimensional_total_variation x = ∑ i : Fin 3, isotropic_diagonal_component m n i x :=
      isotropic_two_dimensional_total_variation_eq_sum_diagonal_components (m := m) (n := n) x
    _ = isotropic_diagonal_component m n 0 x + isotropic_diagonal_component m n 1 x + isotropic_diagonal_component m n 2 x := by
      rw [Fin.sum_univ_three]

end IsotropicTwoDimensionalTotalVariation

end
