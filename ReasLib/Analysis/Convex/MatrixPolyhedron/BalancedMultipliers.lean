/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace
public import ReasLib.Optimization.LinearProgramming
public import ReasLib.Optimization.Constraints.ValidInequality.RowMultiplier
import Mathlib.Tactic.Linarith

/-!
# Balanced row multipliers and affine hulls

A balanced row has both a nonnegative and a nonpositive multiplier representation
with the same value on the right-hand side. For a nonempty feasible region these
are exactly the rows whose dot products are constant on the region. In Euclidean
coordinates they form the orthogonal complement of the direction of the affine
hull, giving a dimension formula.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*,
  Section 3.18.
-/

open scoped Matrix

public section

/-- The polyhedron of row vectors that admit both a nonnegative and a nonpositive multiplier
representation with the same right-hand-side value on `b`. -/
@[expose] def Matrix.balancedRowMultipliers
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {y : Fin n → ℝ |
    ∃ u v : Fin m → ℝ,
      0 ≤ u ∧ v ≤ 0 ∧ y = u ᵥ* A ∧ y = v ᵥ* A ∧ u ⬝ᵥ b = v ⬝ᵥ b}

/-- Membership means that a nonnegative and a nonpositive multiplier both produce the row
vector through `A` and have equal dot products with `b`. -/
theorem Matrix.mem_balancedRowMultipliers_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (y : Fin n → ℝ) :
    y ∈ Matrix.balancedRowMultipliers A b ↔
      ∃ u v : Fin m → ℝ,
        0 ≤ u ∧ v ≤ 0 ∧ y = u ᵥ* A ∧ y = v ᵥ* A ∧ u ⬝ᵥ b = v ⬝ᵥ b :=
  Iff.rfl

/-- The dot product with a balanced multiplier vector is constant on the primal polyhedron. -/
lemma Matrix.exists_constant_dotProduct_of_mem_balancedRowMultipliers
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    {y : Fin n → ℝ}
    (hy : y ∈ Matrix.balancedRowMultipliers A b) :
    ∃ δ : ℝ, ∀ x ∈ primal_feasible_region A b, y ⬝ᵥ x = δ := by
  rcases hy with ⟨u, v, hu_nonneg, hv_nonpos, hu_row, hv_row, huv_eval⟩
  refine ⟨u ⬝ᵥ b, ?_⟩
  intro x hx
  have hAx : A *ᵥ x ≤ b := hx
  have hupper_aux : u ⬝ᵥ (A *ᵥ x) ≤ u ⬝ᵥ b :=
    dotProduct_le_dotProduct_of_nonneg_left hAx hu_nonneg
  have hneg_aux : (-v) ⬝ᵥ (A *ᵥ x) ≤ (-v) ⬝ᵥ b :=
    dotProduct_le_dotProduct_of_nonneg_left hAx (by simpa using neg_nonneg.mpr hv_nonpos)
  have hlower_aux : v ⬝ᵥ b ≤ v ⬝ᵥ (A *ᵥ x) := by
    have hneg' : -(v ⬝ᵥ (A *ᵥ x)) ≤ -(v ⬝ᵥ b) := by
      simpa [dotProduct] using hneg_aux
    linarith
  have hupper : y ⬝ᵥ x ≤ u ⬝ᵥ b := by
    -- The nonnegative certificate gives the upper bound.
    calc
      y ⬝ᵥ x = u ⬝ᵥ (A *ᵥ x) := by rw [hu_row, ← Matrix.dotProduct_mulVec]
      _ ≤ u ⬝ᵥ b := hupper_aux
  have hlower : u ⬝ᵥ b ≤ y ⬝ᵥ x := by
    -- The nonpositive certificate gives the matching lower bound.
    calc
      u ⬝ᵥ b = v ⬝ᵥ b := huv_eval
      _ ≤ v ⬝ᵥ (A *ᵥ x) := hlower_aux
      _ = y ⬝ᵥ x := by rw [hv_row, Matrix.dotProduct_mulVec]
  exact le_antisymm hupper hlower

/-- On a nonempty primal polyhedron, a linear functional with constant dot product admits
balanced multiplier certificates in both directions. -/
lemma Matrix.mem_balancedRowMultipliers_of_constant_dotProduct
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (hP_nonempty : Set.Nonempty (primal_feasible_region A b))
    {y : Fin n → ℝ}
    (hy : ∃ δ : ℝ, ∀ x ∈ primal_feasible_region A b, y ⬝ᵥ x = δ) :
    y ∈ Matrix.balancedRowMultipliers A b := by
  rcases hP_nonempty with ⟨x₀, hx₀⟩
  have hP_nonempty : Set.Nonempty (primal_feasible_region A b) := ⟨x₀, hx₀⟩
  rcases hy with ⟨δ, hδ⟩
  have hvalid_y : is_valid_inequality (primal_feasible_region A b) y δ := by
    rw [is_valid_inequality_iff]
    intro x hx
    exact le_of_eq (hδ x hx)
  have hvalid_neg_y : is_valid_inequality (primal_feasible_region A b) (-y) (-δ) := by
    rw [is_valid_inequality_iff]
    intro x hx
    simp [hδ x hx]
  rcases
      (is_valid_inequality.iff_exists_nonneg_row_multiplier A b y δ
        hP_nonempty).mp hvalid_y with
    ⟨u, hu_nonneg, hu_row, hu_eval_le⟩
  rcases
      (is_valid_inequality.iff_exists_nonneg_row_multiplier A b (-y) (-δ)
        hP_nonempty).mp hvalid_neg_y with
    ⟨w, hw_nonneg, hw_row, hw_eval_le⟩
  have hu_eval_eq : u ⬝ᵥ b = δ := by
    have hu_eval_ge : δ ≤ u ⬝ᵥ b := by
      calc
        δ = y ⬝ᵥ x₀ := (hδ x₀ hx₀).symm
        _ = u ⬝ᵥ (A *ᵥ x₀) := by rw [← hu_row, Matrix.dotProduct_mulVec]
        _ ≤ u ⬝ᵥ b := dotProduct_le_dotProduct_of_nonneg_left hx₀ hu_nonneg
    exact le_antisymm hu_eval_le hu_eval_ge
  have hw_eval_eq : w ⬝ᵥ b = -δ := by
    have hw_eval_ge : -δ ≤ w ⬝ᵥ b := by
      calc
        -δ = (-y) ⬝ᵥ x₀ := by simp [hδ x₀ hx₀]
        _ = w ⬝ᵥ (A *ᵥ x₀) := by rw [← hw_row, Matrix.dotProduct_mulVec]
        _ ≤ w ⬝ᵥ b := dotProduct_le_dotProduct_of_nonneg_left hx₀ hw_nonneg
    exact le_antisymm hw_eval_le hw_eval_ge
  refine ⟨u, -w, hu_nonneg, ?_, hu_row.symm, ?_, ?_⟩
  · simpa using neg_nonpos.mpr hw_nonneg
  · rw [Matrix.neg_vecMul, hw_row, neg_neg]
  · calc
      u ⬝ᵥ b = δ := hu_eval_eq
      _ = (-w) ⬝ᵥ b := by simp [hw_eval_eq]

/-- For a nonempty primal polyhedron, the Euclidean image of the balanced multiplier set
is the orthogonal complement of the direction of the primal affine hull. -/
lemma Matrix.toEuclidean_balancedRowMultipliers_eq_orthogonal_direction
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (hP_nonempty : Set.Nonempty (primal_feasible_region A b)) :
    (Matrix.balancedRowMultipliers A b).toEuclidean =
      (((affineSpan ℝ (primal_feasible_region A b)).direction.toEuclidean)ᗮ :
        Set (EuclideanSpace ℝ (Fin n))) := by
  let e : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases Matrix.exists_constant_dotProduct_of_mem_balancedRowMultipliers A b hx with ⟨δ, hδ⟩
    -- Constancy on the polyhedron places `y` in the orthogonal complement.
    exact (Set.mem_orthogonal_direction_toEuclidean_iff_constant_dotProduct hP_nonempty x).2
      ⟨δ, hδ⟩
  · intro hy
    -- Orthogonality to the affine-span direction yields the balanced certificates.
    let x : Fin n → ℝ := (EuclideanSpace.equiv (Fin n) ℝ) y
    have hx :
        e x ∈ (affineSpan ℝ (primal_feasible_region A b)).direction.toEuclideanᗮ := by
      simpa [e, x] using hy
    refine ⟨x, ?_, ?_⟩
    · exact Matrix.mem_balancedRowMultipliers_of_constant_dotProduct A b
        hP_nonempty <|
        (Set.mem_orthogonal_direction_toEuclidean_iff_constant_dotProduct hP_nonempty x).mp hx
    · simp [x]

/-- If the polyhedron `P = {x : Fin n → ℝ | A *ᵥ x ≤ b}` is nonempty and
`Q = {y : Fin n → ℝ | ∃ u ≥ 0, ∃ v ≤ 0, y = u ᵥ* A = v ᵥ* A ∧ u ⬝ᵥ b = v ⬝ᵥ b}`, then the
affine dimensions of `P` and `Q` add up to `n`. -/
theorem Matrix.finrank_direction_add_finrank_balancedRowMultipliers
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (hP_nonempty : Set.Nonempty (primal_feasible_region A b)) :
    Module.finrank ℝ (affineSpan ℝ (primal_feasible_region A b)).direction +
      Module.finrank ℝ (affineSpan ℝ (Matrix.balancedRowMultipliers A b)).direction =
        n := by
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    (affineSpan ℝ (primal_feasible_region A b)).direction.toEuclidean
  have hQ :
      (Matrix.balancedRowMultipliers A b).toEuclidean =
        (Lᗮ : Set (EuclideanSpace ℝ (Fin n))) := by
    -- First identify the balanced multiplier set with the orthogonal complement.
    simpa [L] using
      Matrix.toEuclidean_balancedRowMultipliers_eq_orthogonal_direction A b hP_nonempty
  have hQdir :
      (affineSpan ℝ (Matrix.balancedRowMultipliers A b).toEuclidean).direction = Lᗮ := by
    rw [hQ]
    rw [show affineSpan ℝ (Lᗮ : Set (EuclideanSpace ℝ (Fin n))) = (Lᗮ).toAffineSubspace from
      AffineSubspace.affineSpan_coe (Lᗮ).toAffineSubspace]
    exact Submodule.toAffineSubspace_direction (Lᗮ)
  have hfinrank :
      Module.finrank ℝ L + Module.finrank ℝ Lᗮ = n := by
    exact EuclideanSpace.finrank_add_finrank_orthogonal L
  calc
    Module.finrank ℝ (affineSpan ℝ (primal_feasible_region A b)).direction +
        Module.finrank ℝ (affineSpan ℝ (Matrix.balancedRowMultipliers A b)).direction
      = Module.finrank ℝ (affineSpan ℝ (primal_feasible_region A b).toEuclidean).direction +
          Module.finrank ℝ
            (affineSpan ℝ (Matrix.balancedRowMultipliers A b).toEuclidean).direction := by
          rw [← Set.finrank_direction_affineSpan_toEuclidean (primal_feasible_region A b),
            ← Set.finrank_direction_affineSpan_toEuclidean (Matrix.balancedRowMultipliers A b)]
    _ = Module.finrank ℝ L + Module.finrank ℝ Lᗮ := by
      rw [Set.direction_affineSpan_toEuclidean, hQdir]
    _ = n := by
      exact hfinrank
