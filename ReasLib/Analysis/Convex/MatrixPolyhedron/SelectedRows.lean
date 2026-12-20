/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.MatrixPolyhedron.ActiveRows
public import ReasLib.Optimization.Constraints.ExposedFace.ActiveConstraints
import ReasLib.Optimization.LinearProgramming.Duality
import Mathlib.Tactic.Linarith

/-!
# Selected constraint rows of a polyhedron

Summing selected rows gives a valid inequality and an explicit nonnegative
dual multiplier supported on those rows. On a nonempty feasible region the
row-sum objective attains its maximum. Equality with the sum of the selected
bounds forces each selected constraint to be tight.

Along a recession direction, a zero row-sum slope forces every selected row
to have zero slope. If the selected rows vanish along an extreme recession ray,
the same holds for every row with positive weight in any dual multiplier for
their sum.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*, Section 3.18.
-/

public section

open scoped Matrix Pointwise

namespace MatrixPolyhedron

/-- If the selected rows vanish along an extreme recession ray, every row with positive
weight in a dual feasible multiplier for their sum also vanishes along that ray. -/
lemma mulVec_eq_zero_of_pos_dualMultiplier
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (hP_nonempty : (primal_feasible_region A b).Nonempty)
    {r : Fin n → ℝ}
    (hr : IsExtremeRayOfPolyhedron (primal_feasible_region A b) r)
    (I : Fin (n - 1) ↪ Fin m)
    (hI_active : ∀ i : Fin (n - 1), (A *ᵥ r) (I i) = 0)
    {u : Fin m → ℝ}
    (hu :
      u ∈ dual_feasible_region A (∑ i : Fin (n - 1), A (I i))) :
    ∀ j : Fin m, 0 < u j → (A *ᵥ r) j = 0 := by
  rcases (mem_dual_feasible_region_iff A (∑ i : Fin (n - 1), A (I i)) u).mp hu with
    ⟨hu_row, hu_nonneg⟩
  have hr_mem_recession := isExtremeRayOfPolyhedron_mem_recessionCone hr
  have hr_nonpos : A *ᵥ r ≤ 0 := by
    -- Rewriting the recession cone as the homogeneous matrix system gives the rowwise slopes.
    rw [polyhedron_recessionCone_eq_homogeneous_solution_set A b hP_nonempty] at hr_mem_recession
    exact hr_mem_recession
  have hrow_sum_zero : (∑ i : Fin (n - 1), A (I i)) ⬝ᵥ r = 0 := by
    calc
      (∑ i : Fin (n - 1), A (I i)) ⬝ᵥ r = ∑ i : Fin (n - 1), (A *ᵥ r) (I i) := by
        simp only [sum_dotProduct, Matrix.mulVec]
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        exact hI_active i
  have hdual_eval_zero : u ⬝ᵥ (A *ᵥ r) = 0 := by
    -- Evaluate the dual equality `u ᵥ* A = ∑ A (I i)` on the extreme-ray direction `r`.
    calc
      u ⬝ᵥ (A *ᵥ r) = (u ᵥ* A) ⬝ᵥ r := by
        rw [Matrix.dotProduct_mulVec]
      _ = (∑ i : Fin (n - 1), A (I i)) ⬝ᵥ r := by
        rw [hu_row]
      _ = 0 := hrow_sum_zero
  have hneg_sum_zero : ∑ j : Fin m, -(u j * (A *ᵥ r) j) = 0 := by
    -- Negating the zero sum puts every term into a nonnegative form.
    simpa [dotProduct] using congrArg Neg.neg hdual_eval_zero
  have hneg_term_zero :
      ∀ j : Fin m, -(u j * (A *ᵥ r) j) = 0 := by
    intro j
    exact
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _hk ↦
          neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hu_nonneg k) (hr_nonpos k)))).1
        hneg_sum_zero j (Finset.mem_univ j)
  intro j huj_pos
  have hprod_zero : u j * (A *ᵥ r) j = 0 := by
    exact neg_eq_zero.mp (hneg_term_zero j)
  exact (mul_eq_zero.mp hprod_zero).resolve_left (ne_of_gt huj_pos)

/-- Summing the rows indexed by `I` produces a valid inequality of the
ambient polyhedron. -/
lemma isValidInequality_sum_selectedRows
    {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Fin k ↪ Fin m) :
    is_valid_inequality (primal_feasible_region A b)
      (∑ i : Fin k, A (I i))
      (∑ i : Fin k, b (I i)) := by
  rw [is_valid_inequality_iff]
  intro x hx
  -- Sum the defining inequalities row by row along the chosen injection.
  calc
    (∑ i : Fin k, A (I i)) ⬝ᵥ x = ∑ j : Fin n, ((∑ i : Fin k, A (I i)) j) * x j := by
      simp [dotProduct]
    _ = ∑ j : Fin n, (∑ i : Fin k, A (I i) j) * x j := by
      simp
    _ = ∑ j : Fin n, ∑ i : Fin k, A (I i) j * x j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_mul]
    _ = ∑ i : Fin k, ∑ j : Fin n, A (I i) j * x j := by
      rw [Finset.sum_comm]
    _ = ∑ i : Fin k, Matrix.mulVec A x (I i) := by
      simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ i : Fin k, b (I i) := by
      exact Finset.sum_le_sum fun i hi ↦ hx (I i)

/-- The dual multiplier supported on the selected rows records each row
of `I` with coefficient `1`. -/
@[expose] def selectedRowsMultiplier
    {m k : ℕ} (I : Fin k ↪ Fin m) : Fin m → ℝ :=
  fun j ↦ ∑ i : Fin k, if I i = j then 1 else 0

/-- The selected-row dual multiplier is entrywise nonnegative. -/
lemma selectedRowsMultiplier_nonneg
    {m k : ℕ} (I : Fin k ↪ Fin m) :
    0 ≤ selectedRowsMultiplier I := by
  -- Each coordinate is a finite sum of `0`s and `1`s.
  intro j
  exact Finset.sum_nonneg fun i _ ↦ by split <;> simp

/-- The selected-row dual multiplier reproduces the sum of the chosen
rows under left multiplication. -/
lemma selectedRowsMultiplier_vecMul
    {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin k ↪ Fin m) :
    Matrix.vecMul (selectedRowsMultiplier I) A = ∑ i : Fin k, A (I i) := by
  -- Expand the left multiplication and collapse the indicator sum at each chosen row.
  ext j
  calc
    (Matrix.vecMul (selectedRowsMultiplier I) A) j
        = ∑ t : Fin m, selectedRowsMultiplier I t * A t j := by
            simp [Matrix.vecMul, dotProduct]
    _ = ∑ t : Fin m, (∑ i : Fin k, if I i = t then 1 else 0) * A t j := by
          simp [selectedRowsMultiplier]
    _ = ∑ i : Fin k, ∑ t : Fin m, (if I i = t then 1 else 0) * A t j := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
    _ = ∑ i : Fin k, A (I i) j := by
          apply Finset.sum_congr rfl
          intro i hi
          simp
    _ = (∑ i : Fin k, A (I i)) j := by
          simp

/-- The selected-row dual multiplier evaluates on `b` as the sum of the
selected right-hand sides. -/
lemma selectedRowsMultiplier_dotProduct
    {m k : ℕ}
    (b : Fin m → ℝ)
    (I : Fin k ↪ Fin m) :
    selectedRowsMultiplier I ⬝ᵥ b = ∑ i : Fin k, b (I i) := by
  -- The same indicator collapse works for the right-hand side vector.
  calc
    selectedRowsMultiplier I ⬝ᵥ b
        = ∑ t : Fin m, selectedRowsMultiplier I t * b t := by
            simp [dotProduct]
    _ = ∑ t : Fin m, (∑ i : Fin k, if I i = t then 1 else 0) * b t := by
          simp [selectedRowsMultiplier]
    _ = ∑ i : Fin k, ∑ t : Fin m, (if I i = t then 1 else 0) * b t := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
    _ = ∑ i : Fin k, b (I i) := by
          apply Finset.sum_congr rfl
          intro i hi
          simp

/-- The selected-row dual multiplier is dual feasible for the row-sum
objective attached to `I`. -/
lemma selectedRowsMultiplier_mem_dualFeasible
    {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (I : Fin k ↪ Fin m) :
    selectedRowsMultiplier I ∈
      dual_feasible_region A (∑ i : Fin k, A (I i)) := by
  -- Dual feasibility is exactly the row-sum identity together with coordinatewise nonnegativity.
  rw [mem_dual_feasible_region_iff]
  exact ⟨selectedRowsMultiplier_vecMul A I, selectedRowsMultiplier_nonneg I⟩

/-- The selected-row-sum objective attains a maximum on
`primal_feasible_region A b`. -/
lemma exists_nonempty_selectedRows_faceSet
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (hP_nonempty : (primal_feasible_region A b).Nonempty)
    (I : Fin (n - 1) ↪ Fin m) :
    ∃ β : ℝ,
      (face_set (primal_feasible_region A b)
        (∑ i : Fin (n - 1), A (I i))
        β).Nonempty := by
  let c : Fin n → ℝ := ∑ i : Fin (n - 1), A (I i)
  have hP_primal : Set.Nonempty (primal_feasible_region A b) := by
    simpa [primal_feasible_region, primal_feasible_region] using hP_nonempty
  have hD_nonempty : Set.Nonempty (dual_feasible_region A c) := by
    refine ⟨selectedRowsMultiplier I, ?_⟩
    -- The selected-row indicator multiplier is a concrete dual-feasible point for the row-sum
    -- objective.
    simpa [c] using selectedRowsMultiplier_mem_dualFeasible A I
  obtain ⟨xStar, hxStar, _hGreatest⟩ :=
    linear_programming_duality_primal_optimum_exists A b c hP_primal hD_nonempty
  refine ⟨c ⬝ᵥ xStar, xStar, ?_⟩
  rw [mem_face_set_iff]
  constructor
  · -- The primal optimizer is feasible for the ambient polyhedron.
    simpa [primal_feasible_region, primal_feasible_region] using hxStar
  · -- Its own objective value is the exposing equality of the optimal face.
    rfl

/-- A feasible point attaining the sum of the selected row bounds is tight in
every selected row. -/
lemma selectedRows_faceSet_subset_activeConstraintFace
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Fin (n - 1) ↪ Fin m) :
    face_set (primal_feasible_region A b)
      (∑ i : Fin (n - 1), A (I i))
      (∑ i : Fin (n - 1), b (I i)) ⊆
      active_constraint_face A b (Set.range I) := by
  intro x hx
  rw [mem_face_set_iff] at hx
  have hx_sum :
      ∑ i : Fin (n - 1), (A *ᵥ x) (I i) = ∑ i : Fin (n - 1), b (I i) := by
    -- Rewrite the face equality as equality of the selected row evaluations.
    calc
      ∑ i : Fin (n - 1), (A *ᵥ x) (I i)
          = (∑ i : Fin (n - 1), A (I i)) ⬝ᵥ x := by
              simp only [sum_dotProduct, Matrix.mulVec]
      _ = ∑ i : Fin (n - 1), b (I i) := hx.2
  refine (mem_active_constraint_face_iff).2 ?_
  constructor
  · intro j hj
    rcases hj with ⟨i, rfl⟩
    have hslack_sum :
        ∑ t : Fin (n - 1), (b (I t) - (A *ᵥ x) (I t)) = 0 := by
      rw [Finset.sum_sub_distrib, hx_sum, sub_self]
    have hslack_zero :
        ∀ t : Fin (n - 1), b (I t) - (A *ᵥ x) (I t) = 0 := by
      intro t
      exact
        (Finset.sum_eq_zero_iff_of_nonneg
          (fun u _hu ↦ sub_nonneg.mpr (hx.1 (I u)))).1
          hslack_sum t (Finset.mem_univ t)
    exact (sub_eq_zero.mp (hslack_zero i)).symm
  · intro j hj
    -- Outside the selected rows, feasibility in the ambient polyhedron already gives the bound.
    exact hx.1 j

/-- Attainment of the sum of the selected row bounds gives a point in the selected
active-constraint face. -/
private lemma selectedRows_activeConstraintFace_nonempty
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Fin (n - 1) ↪ Fin m)
    (hFace_nonempty :
      (face_set (primal_feasible_region A b)
        (∑ i : Fin (n - 1), A (I i))
        (∑ i : Fin (n - 1), b (I i))).Nonempty) :
    (active_constraint_face A b (Set.range I)).Nonempty := by
  rcases hFace_nonempty with ⟨x, hx⟩
  -- Push the existing nonempty equality face witness into the candidate selected-rows face.
  exact ⟨x, selectedRows_faceSet_subset_activeConstraintFace A b I hx⟩

/-- If a recession direction makes the selected row-sum functional
vanish, then each selected row already vanishes on that direction. -/
lemma selectedRows_mulVec_eq_zero_of_sum_eq_zero
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (hP_nonempty : (primal_feasible_region A b).Nonempty)
    (I : Fin (n - 1) ↪ Fin m)
    {s : Fin n → ℝ}
    (hs : s ∈ recessionCone ℝ (primal_feasible_region A b))
    (hsum_zero : (∑ i : Fin (n - 1), A (I i)) ⬝ᵥ s = 0) :
    ∀ i : Fin (n - 1), (A *ᵥ s) (I i) = 0 := by
  have hs_nonpos : A *ᵥ s ≤ 0 := by
    -- Rewriting the recession cone as the homogeneous matrix system gives rowwise nonpositivity.
    rw [polyhedron_recessionCone_eq_homogeneous_solution_set A b hP_nonempty] at hs
    exact hs
  have hsum_rows :
      (∑ i : Fin (n - 1), A (I i)) ⬝ᵥ s = ∑ i : Fin (n - 1), (A *ᵥ s) (I i) := by
    simp only [sum_dotProduct, Matrix.mulVec]
  have hsum_terms : ∑ i : Fin (n - 1), (A *ᵥ s) (I i) = 0 := by
    simpa [hsum_rows] using hsum_zero
  have hsum_eval :
      (∑ i : Fin (n - 1), -((A *ᵥ s) (I i))) = 0 := by
    -- Negating the vanishing sum puts the terms in a nonnegative form.
    simpa using congrArg Neg.neg hsum_terms
  have hterm_zero :
      ∀ i : Fin (n - 1), -((A *ᵥ s) (I i)) = 0 := by
    intro i
    exact
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _hj ↦ neg_nonneg.mpr (hs_nonpos (I j)))).1 hsum_eval i (Finset.mem_univ i)
  intro i
  have hneg : -((A *ᵥ s) (I i)) = 0 := hterm_zero i
  linarith

end MatrixPolyhedron
