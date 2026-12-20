/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.MatrixPolyhedron.Recession
public import ReasLib.Optimization.Constraints.ValidInequality.RowMultiplier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact row multipliers for valid inequalities

When a polyhedron has greater affine dimension than its recession cone,
a nonnegative row combination can have zero normal and strictly positive
right-hand side. Adding a multiple of this combination to a certificate
of validity makes the right-hand side exact. The result applies in
particular to positive-dimensional polytopes. The zero matrix and zero
right-hand side give a counterexample under nonemptiness alone.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 3.18.
-/

public section

open scoped Matrix

/-- The dimension gap provides a nonnegative multiplier that annihilates
the rows of `A` while having strictly positive value on `b`. -/
lemma exists_positive_zero_row_multiplier_of_dim_gap
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (hdim : polyhedronDim (primal_feasible_region A b) > recessionConeDim (primal_feasible_region A b)) :
    ∃ w : Fin m → ℝ, 0 ≤ w ∧ w ᵥ* A = 0 ∧ 0 < w ⬝ᵥ b := by
  let P := primal_feasible_region A b
  have hP_nonempty :
      P.Nonempty :=
    polyhedron_nonempty_of_dim_gt_dim_recession A b hdim
  obtain ⟨e, he_recession, he_nonconstant⟩ :=
    exists_nonconstant_functional_vanishing_on_recession_cone A b hdim
  have hhom_nonempty :
      (primal_feasible_region A (0 : Fin m → ℝ)).Nonempty := by
    -- The homogeneous system always contains the zero vector.
    refine ⟨0, ?_⟩
    simp [primal_feasible_region]
  have hvalid_e :
      is_valid_inequality (primal_feasible_region A (0 : Fin m → ℝ)) e 0 := by
    apply is_valid_inequality_iff.mpr
    intro r hr
    have hr_rec : r ∈ recessionCone ℝ P := by
      rw [polyhedron_recessionCone_eq_homogeneous_solution_set A b hP_nonempty]
      exact hr
    have hzero : e ⬝ᵥ r = 0 := he_recession r hr_rec
    simp [hzero]
  have hvalid_neg_e :
      is_valid_inequality (primal_feasible_region A (0 : Fin m → ℝ)) (-e) 0 := by
    apply is_valid_inequality_iff.mpr
    intro r hr
    have hr_rec : r ∈ recessionCone ℝ P := by
      rw [polyhedron_recessionCone_eq_homogeneous_solution_set A b hP_nonempty]
      exact hr
    have hzero : e ⬝ᵥ r = 0 := he_recession r hr_rec
    simp [hzero]
  obtain ⟨uPlus, huPlus_nonneg, huPlus_row, huPlus_eval⟩ :=
    (is_valid_inequality.iff_exists_nonneg_row_multiplier A (0 : Fin m → ℝ) e 0
      hhom_nonempty).mp hvalid_e
  obtain ⟨uMinus, huMinus_nonneg, huMinus_row, huMinus_eval⟩ :=
    (is_valid_inequality.iff_exists_nonneg_row_multiplier A (0 : Fin m → ℝ) (-e) 0
      hhom_nonempty).mp hvalid_neg_e
  have hpair_ne :
      ∃ x y : Fin n → ℝ,
        x ∈ P ∧ y ∈ P ∧ e ⬝ᵥ x ≠ e ⬝ᵥ y := by
    by_contra hpair_ne
    obtain ⟨x₀, hx₀⟩ := hP_nonempty
    apply he_nonconstant
    refine ⟨e ⬝ᵥ x₀, fun x hx ↦ ?_⟩
    by_contra hne
    exact hpair_ne ⟨x, x₀, hx, hx₀, hne⟩
  have hpair_lt :
      ∃ x y : Fin n → ℝ,
        x ∈ P ∧ y ∈ P ∧ e ⬝ᵥ x < e ⬝ᵥ y := by
    obtain ⟨x, y, hx, hy, hxy_ne⟩ := hpair_ne
    rcases lt_or_gt_of_ne hxy_ne with hxy_lt | hyx_lt
    · exact ⟨x, y, hx, hy, hxy_lt⟩
    · exact ⟨y, x, hy, hx, hyx_lt⟩
  obtain ⟨x, y, hxP, hyP, hxy_lt⟩ := hpair_lt
  have hy_upper : e ⬝ᵥ y ≤ uPlus ⬝ᵥ b := by
    -- The `uPlus` certificate bounds `e` from above on all feasible points of `P`.
    calc
      e ⬝ᵥ y = uPlus ⬝ᵥ (A *ᵥ y) := by
        rw [← huPlus_row, Matrix.dotProduct_mulVec]
      _ ≤ uPlus ⬝ᵥ b := dotProduct_le_dotProduct_of_nonneg_left hyP huPlus_nonneg
  have hx_lower : -(e ⬝ᵥ x) ≤ uMinus ⬝ᵥ b := by
    -- The `uMinus` certificate bounds `-e` from above, hence `e` from below.
    calc
      -(e ⬝ᵥ x) = (-e) ⬝ᵥ x := by simp
      _ = uMinus ⬝ᵥ (A *ᵥ x) := by
        rw [← huMinus_row, Matrix.dotProduct_mulVec]
      _ ≤ uMinus ⬝ᵥ b := dotProduct_le_dotProduct_of_nonneg_left hxP huMinus_nonneg
  let w : Fin m → ℝ := uPlus + uMinus
  have hw_eval_pos : 0 < w ⬝ᵥ b := by
    have hgap_pos : 0 < e ⬝ᵥ y - e ⬝ᵥ x := sub_pos.mpr hxy_lt
    have hgap_le : e ⬝ᵥ y - e ⬝ᵥ x ≤ w ⬝ᵥ b := by
      -- Adding the upper and lower bounds produces a positive right-hand-side slack.
      calc
        e ⬝ᵥ y - e ⬝ᵥ x = e ⬝ᵥ y + -(e ⬝ᵥ x) := by ring
        _ ≤ uPlus ⬝ᵥ b + uMinus ⬝ᵥ b := add_le_add hy_upper hx_lower
        _ = w ⬝ᵥ b := by
          dsimp [w]
          rw [add_dotProduct]
    exact lt_of_lt_of_le hgap_pos hgap_le
  refine ⟨w, ?_, ?_, hw_eval_pos⟩
  · intro i
    -- Sum the two nonnegative row multipliers coordinatewise.
    dsimp [w]
    exact add_nonneg (huPlus_nonneg i) (huMinus_nonneg i)
  · -- The row images cancel because `uPlus` and `uMinus` certify `e` and `-e`.
    calc
      w ᵥ* A = uPlus ᵥ* A + uMinus ᵥ* A := by
        dsimp [w]
        rw [Matrix.add_vecMul]
      _ = e + (-e) := by rw [huPlus_row, huMinus_row]
      _ = 0 := by simp

/-- Let `P := primal_feasible_region A b`. If `dim(P) > dim(rec(P))`, then the
inequality `c ⬝ᵥ x ≤ δ` is valid for `P` if and only if there exists a nonnegative row multiplier
`u` for `A *ᵥ x ≤ b` that certifies the same inequality and is exact on the right-hand side. -/
theorem is_valid_inequality.iff_exists_exact_row_multiplier_of_dim_gap
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (c : Fin n → ℝ)
    (δ : ℝ)
    (hdim : polyhedronDim (primal_feasible_region A b) > recessionConeDim (primal_feasible_region A b)) :
    is_valid_inequality (primal_feasible_region A b) c δ ↔
      ∃ u : Fin m → ℝ, 0 ≤ u ∧ u ᵥ* A = c ∧ u ⬝ᵥ b = δ := by
  have hP_nonempty :
      (primal_feasible_region A b).Nonempty :=
    polyhedron_nonempty_of_dim_gt_dim_recession A b hdim
  constructor
  · intro hvalid
    obtain ⟨u, hu_nonneg, hu_row, hu_eval_le⟩ :=
      (is_valid_inequality.iff_exists_nonneg_row_multiplier A b c δ hP_nonempty).mp hvalid
    obtain ⟨w, hw_nonneg, hw_row, hw_eval_pos⟩ :=
      exists_positive_zero_row_multiplier_of_dim_gap A b hdim
    let t : ℝ := (δ - u ⬝ᵥ b) / (w ⬝ᵥ b)
    have ht_nonneg : 0 ≤ t := by
      -- The correcting scalar is nonnegative because `u ⬝ᵥ b ≤ δ` and `w ⬝ᵥ b > 0`.
      dsimp [t]
      exact div_nonneg (sub_nonneg.mpr hu_eval_le) hw_eval_pos.le
    have ht_mul :
        t * (w ⬝ᵥ b) = δ - u ⬝ᵥ b := by
      -- Clearing the positive denominator computes the exact slack correction.
      dsimp [t]
      field_simp [hw_eval_pos.ne']
    refine ⟨u + t • w, ?_, ?_, ?_⟩
    · intro i
      -- Coordinatewise nonnegativity is preserved by adding a nonnegative multiple of `w`.
      dsimp [t]
      exact add_nonneg (hu_nonneg i) (mul_nonneg ht_nonneg (hw_nonneg i))
    · -- The correction multiplier lies in the left kernel of `A`, so the row equation is unchanged.
      calc
        (u + t • w) ᵥ* A = u ᵥ* A + (t • w) ᵥ* A := by
          rw [Matrix.add_vecMul]
        _ = c + t • (w ᵥ* A) := by
          rw [hu_row, Matrix.smul_vecMul]
        _ = c := by simp [hw_row]
    · -- The positive zero-row multiplier adjusts the right-hand side from `u ⬝ᵥ b` up to `δ`.
      have hsum :
          u ⬝ᵥ b + t * (w ⬝ᵥ b) = δ := by
        linarith
      calc
        (u + t • w) ⬝ᵥ b = u ⬝ᵥ b + t * (w ⬝ᵥ b) := by
          simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]
        _ = δ := hsum
  · rintro ⟨u, hu_nonneg, hu_row, hu_eval⟩
    apply is_valid_inequality_iff.mpr
    intro x hx
    -- Weak duality closes the reverse implication directly from the exact row certificate.
    calc
      c ⬝ᵥ x = (u ᵥ* A) ⬝ᵥ x := by rw [← hu_row]
      _ = u ⬝ᵥ (A *ᵥ x) := by rw [Matrix.dotProduct_mulVec]
      _ ≤ u ⬝ᵥ b := dotProduct_le_dotProduct_of_nonneg_left hx hu_nonneg
      _ = δ := hu_eval

/-- If the feasible region of `A *ᵥ x ≤ b` is a polytope of positive affine dimension,
`c ⬝ᵥ x ≤ δ` is valid on it exactly when there is a nonnegative row multiplier `u`
with `u ᵥ* A = c` and `u ⬝ᵥ b = δ`. -/
theorem is_valid_inequality.iff_exists_exact_row_multiplier_of_polytope_pos_dim
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (c : Fin n → ℝ)
    (δ : ℝ)
    (hP_polytope : (primal_feasible_region A b).IsPolytope ℝ)
    (hP_dim : 0 < polyhedronDim (primal_feasible_region A b)) :
    is_valid_inequality (primal_feasible_region A b) c δ ↔
      ∃ u : Fin m → ℝ, 0 ≤ u ∧ u ᵥ* A = c ∧ u ⬝ᵥ b = δ :=
  is_valid_inequality.iff_exists_exact_row_multiplier_of_dim_gap A b c δ
    (recessionConeDim_lt_polyhedronDim_of_polytope_pos_dim A b hP_polytope hP_dim)

/-- Replacing `dim(P) > dim(rec(P))` by nonemptiness does not suffice: for the
nonempty polyhedron `P := primal_feasible_region 0 0`, the valid inequality `0 ⬝ᵥ x ≤ 1` has no exact
row-multiplier certificate. -/
theorem is_valid_inequality.exact_row_multiplier_counterexample :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let b : Fin 1 → ℝ := 0
    let P := primal_feasible_region A b
    is_valid_inequality P (0 : Fin 1 → ℝ) 1 ∧
      Set.Nonempty P ∧
      ¬ ∃ u : Fin 1 → ℝ, 0 ≤ u ∧ u ᵥ* A = (0 : Fin 1 → ℝ) ∧ u ⬝ᵥ b = 1 := by
  dsimp only
  refine ⟨is_valid_inequality_iff.mpr (fun _ ↦ by simp), ⟨0, ?_⟩, ?_⟩
  · simp [primal_feasible_region]
  · rintro ⟨u, _, _, hu⟩
    simp at hu
