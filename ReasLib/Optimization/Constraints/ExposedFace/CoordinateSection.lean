/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
-/

module

public import ReasLib.Optimization.Constraints.ExposedFace
public import ReasLib.Optimization.Constraints.ValidInequality.RowMultiplier

/-!
# Lifting inequalities from a coordinate section

The section of the polyhedron `b ≤ A *ᵥ x` at `x j = 0` is the feasible set obtained by
adding a single coordinate equality. When the section is nonempty, a valid lower bound
there extends to the whole polyhedron after adding a suitable multiple of `x j` to the
linear form. The right-hand side is preserved.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 3.18.
-/

open scoped Matrix

public section

namespace primal_feasible_region

variable {m n : ℕ}

/-- The equality section of `primal_feasible_region (-A) (-b)` defined by the coordinate
functional `Pi.single j 1` at level zero consists of the points satisfying
`b ≤ A *ᵥ x` and `x j = 0`. -/
theorem mem_neg_coordinate_section_iff
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {j : Fin n} {x : Fin n → ℝ} :
    x ∈ face_set (primal_feasible_region (-A) (-b)) (Pi.single j (1 : ℝ)) 0 ↔
      b ≤ A *ᵥ x ∧ x j = 0 := by
  rw [mem_face_set_iff, mem_primal_feasible_region_iff, Matrix.neg_mulVec, neg_le_neg_iff,
    single_one_dotProduct]

/-- The zero coordinate section of the negated system `(-A) *ᵥ x ≤ -b` equals the mixed
system obtained by adding the single equality row `Pi.single j 1` with right-hand side zero. -/
theorem mem_neg_coordinate_section_iff_mem_mixed
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {j : Fin n} {x : Fin n → ℝ} :
    x ∈ face_set (primal_feasible_region (-A) (-b)) (Pi.single j (1 : ℝ)) 0 ↔
      x ∈ mixed_constraint_polyhedron (-A) (-b) (fun _ ↦ Pi.single j (1 : ℝ))
        (0 : Fin 1 → ℝ) := by
  rw [mem_face_set_iff, mem_primal_feasible_region_iff, mem_mixed_constraint_polyhedron]
  have hrow : ((fun _ : Fin 1 ↦ Pi.single j (1 : ℝ)) *ᵥ x) =
      fun _ : Fin 1 ↦ Pi.single j (1 : ℝ) ⬝ᵥ x := rfl
  rw [hrow]
  constructor
  · rintro ⟨hx, hj⟩
    exact ⟨hx, funext fun _ ↦ hj⟩
  · rintro ⟨hx, hj⟩
    exact ⟨hx, congrFun hj 0⟩

/-- If `β ≤ α ⬝ᵥ x` holds on the nonempty section `x j = 0` of `{x | b ≤ A *ᵥ x}`,
adding one real multiple of the coordinate `x j` to the linear form gives a valid lower
bound with the same `β` on the whole feasible region. -/
theorem exists_valid_ge_lift_from_coordinate_section
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (j : Fin n)
    (α : Fin n → ℝ)
    (β : ℝ)
    (h_section_nonempty :
      Set.Nonempty (face_set (primal_feasible_region (-A) (-b)) (Pi.single j (1 : ℝ)) 0))
    (hvalid :
      ∀ ⦃x : Fin n → ℝ⦄,
        x ∈ face_set (primal_feasible_region (-A) (-b)) (Pi.single j (1 : ℝ)) 0 →
          β ≤ α ⬝ᵥ x) :
    ∃ c : ℝ,
      ∀ ⦃x : Fin n → ℝ⦄,
        x ∈ primal_feasible_region (-A) (-b) →
          β ≤ (α + c • Pi.single j (1 : ℝ)) ⬝ᵥ x := by
  let Cj : Matrix (Fin 1) (Fin n) ℝ := fun _ ↦ Pi.single j (1 : ℝ)
  have hmixed_nonempty : (mixed_constraint_polyhedron (-A) (-b) Cj 0).Nonempty := by
    obtain ⟨x, hx⟩ := h_section_nonempty
    exact ⟨x, mem_neg_coordinate_section_iff_mem_mixed.mp hx⟩
  have hvalid_mixed : is_valid_inequality (mixed_constraint_polyhedron (-A) (-b) Cj 0)
      (-α) (-β) := by
    apply valid_ge_inequality_iff_is_valid_inequality_neg.mp
    intro x hx
    exact hvalid (mem_neg_coordinate_section_iff_mem_mixed.mpr hx)
  obtain ⟨v, hv⟩ :=
    is_valid_inequality.exists_sub_eq_row_multiplier (-A) (-b) Cj 0 (-α) (-β)
      hmixed_nonempty hvalid_mixed
  have hrow : v ᵥ* Cj = (v 0) • Pi.single j (1 : ℝ) := by
    rw [Matrix.vecMul_eq_sum, Fin.sum_univ_one]
  simp only [hrow, dotProduct_zero, sub_zero] at hv
  refine ⟨v 0, valid_ge_inequality_iff_is_valid_inequality_neg.mpr ?_⟩
  simpa only [sub_eq_add_neg, neg_add_rev, add_comm] using hv

end primal_feasible_region
