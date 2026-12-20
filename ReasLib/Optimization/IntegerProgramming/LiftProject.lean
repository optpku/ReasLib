/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.SplitClosure
public import ReasLib.Optimization.IntegerProgramming.SplitDisjunction
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import ReasLib.Analysis.Convex.SupportingHyperplane

/-!
# Coordinate lift-and-project closures

The lift-and-project hull for a coordinate is the convex hull of the two
sections where that coordinate is zero or one. Intersecting the hulls for
a chosen set of coordinates gives the lift-and-project closure. This module
also defines the iterates of the closure over a prefix of coordinates.

Coordinate hulls and their finite intersections preserve polyhedrality. When
the selected coordinates lie in the unit interval, the split closure is
contained in the lift-and-project closure.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapter 5.
-/

open scoped Matrix

public section

variable {m n : ℕ}

/-- For a coordinate `j`, the set `P_j` is the convex hull of the
two coordinate sections of `P` cut out by `x_j = 0` and `x_j = 1`. -/
@[expose] def coordinate_lift_project_hull
    (P : Set (Fin n → ℝ))
    (j : Fin n) : Set (Fin n → ℝ) :=
  convexHull ℝ ((P ∩ {x : Fin n → ℝ | x j = 0}) ∪ (P ∩ {x : Fin n → ℝ | x j = 1}))

/-- The coordinate lift-and-project hull is definitionally the convex hull of the two coordinate
faces `x_j = 0` and `x_j = 1`. -/
theorem coordinate_lift_project_hull_def
    (P : Set (Fin n → ℝ))
    (j : Fin n) :
    coordinate_lift_project_hull P j =
      convexHull ℝ ((P ∩ {x : Fin n → ℝ | x j = 0}) ∪ (P ∩ {x : Fin n → ℝ | x j = 1})) := rfl

/-- The coordinate lift-project hull of a convex set stays inside the
original set. -/
lemma coordinate_lift_project_hull_subset_of_convex
    (P : Set (Fin n → ℝ))
    (hP : Convex ℝ P)
    (j : Fin n) :
    coordinate_lift_project_hull P j ⊆ P := by
  intro x hx
  rw [coordinate_lift_project_hull_def] at hx
  -- The split faces lie inside `P`, so convexity of `P` absorbs their convex hull.
  refine (convexHull_min ?_ hP) hx
  intro y hy
  rcases hy with hy | hy
  · exact hy.1
  · exact hy.1

/-- Enlarging a set enlarges its lift-and-project hull at any fixed coordinate. -/
theorem coordinate_lift_project_hull_mono
    {P Q : Set (Fin n → ℝ)}
    (hPQ : P ⊆ Q)
    (j : Fin n) :
    coordinate_lift_project_hull P j ⊆ coordinate_lift_project_hull Q j := by
  rw [coordinate_lift_project_hull_def, coordinate_lift_project_hull_def]
  exact convexHull_mono <| by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl ⟨hPQ hx.1, hx.2⟩
    · exact Or.inr ⟨hPQ hx.1, hx.2⟩

/-- If every point of `A` has its `j`th coordinate in `[0, 1]`, the lift-and-project hull
at `j` of `convexHull ℝ A` is the convex hull of the union of the zero and one slices of `A`. -/
theorem coordinate_lift_project_hull_convexHull_eq_of_coordinate_bounds
    {n : ℕ}
    (A : Set (Fin n → ℝ))
    (j : Fin n)
    (hA_bounds : ∀ x ∈ A, 0 ≤ x j ∧ x j ≤ 1) :
    coordinate_lift_project_hull (convexHull ℝ A) j =
      convexHull ℝ
        ((A ∩ {x : Fin n → ℝ | x j = 0}) ∪
          (A ∩ {x : Fin n → ℝ | x j = 1})) := by
  let πj : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) j
  have hpreimageZero : (-πj) ⁻¹' ({0} : Set ℝ) = {x : Fin n → ℝ | x j = 0} := by
    ext x
    simp [πj]
  have hpreimageOne : πj ⁻¹' ({1} : Set ℝ) = {x : Fin n → ℝ | x j = 1} := by
    ext x
    simp [πj]
  -- Identify the two supporting hyperplane slices of `convexHull ℝ A`.
  have hsliceZero :
      convexHull ℝ A ∩ {x : Fin n → ℝ | x j = 0} =
        convexHull ℝ (A ∩ {x : Fin n → ℝ | x j = 0}) := by
    have hA_nonpos : A ⊆ (-πj) ⁻¹' Set.Iic (0 : ℝ) := by
      intro x hx
      have hxj_nonneg := (hA_bounds x hx).1
      simpa [πj, LinearMap.proj_apply] using neg_nonpos.mpr hxj_nonneg
    calc
      convexHull ℝ A ∩ {x : Fin n → ℝ | x j = 0}
          = convexHull ℝ A ∩ (-πj) ⁻¹' ({0} : Set ℝ) := by
              rw [hpreimageZero]
      _ = convexHull ℝ (A ∩ (-πj) ⁻¹' ({0} : Set ℝ)) :=
            convexHull_inter_hyperplane_eq A (-πj) (0 : ℝ) hA_nonpos
      _ = convexHull ℝ (A ∩ {x : Fin n → ℝ | x j = 0}) := by
            rw [hpreimageZero]
  have hsliceOne :
      convexHull ℝ A ∩ {x : Fin n → ℝ | x j = 1} =
        convexHull ℝ (A ∩ {x : Fin n → ℝ | x j = 1}) := by
    have hA_le_one : A ⊆ πj ⁻¹' Set.Iic (1 : ℝ) := by
      intro x hx
      exact (hA_bounds x hx).2
    calc
      convexHull ℝ A ∩ {x : Fin n → ℝ | x j = 1}
          = convexHull ℝ A ∩ πj ⁻¹' ({1} : Set ℝ) := by
              rw [hpreimageOne]
      _ = convexHull ℝ (A ∩ πj ⁻¹' ({1} : Set ℝ)) :=
            convexHull_inter_hyperplane_eq A πj (1 : ℝ) hA_le_one
      _ = convexHull ℝ (A ∩ {x : Fin n → ℝ | x j = 1}) := by
            rw [hpreimageOne]
  -- After replacing each slice by the convex hull of its generators, collapse the nested hulls.
  calc
    coordinate_lift_project_hull (convexHull ℝ A) j
        = convexHull ℝ
            (((convexHull ℝ A) ∩ {x : Fin n → ℝ | x j = 0}) ∪
              ((convexHull ℝ A) ∩ {x : Fin n → ℝ | x j = 1})) := by
            rw [coordinate_lift_project_hull_def]
    _ = convexHull ℝ
          (convexHull ℝ (A ∩ {x : Fin n → ℝ | x j = 0}) ∪
            ((convexHull ℝ A) ∩ {x : Fin n → ℝ | x j = 1})) := by
          rw [hsliceZero]
    _ = convexHull ℝ
          (convexHull ℝ (A ∩ {x : Fin n → ℝ | x j = 0}) ∪
            convexHull ℝ (A ∩ {x : Fin n → ℝ | x j = 1})) := by
          rw [hsliceOne]
    _ = convexHull ℝ
          ((A ∩ {x : Fin n → ℝ | x j = 0}) ∪
            convexHull ℝ (A ∩ {x : Fin n → ℝ | x j = 1})) := by
          rw [convexHull_convexHull_union_left]
    _ = convexHull ℝ
          ((A ∩ {x : Fin n → ℝ | x j = 0}) ∪
            (A ∩ {x : Fin n → ℝ | x j = 1})) := by
          rw [convexHull_convexHull_union_right]

/-- The lift-and-project hull at a fixed coordinate is idempotent on arbitrary sets. -/
theorem coordinate_lift_project_hull_idempotent
    (A : Set (Fin n → ℝ))
    (i : Fin n) :
    coordinate_lift_project_hull (coordinate_lift_project_hull A i) i =
      coordinate_lift_project_hull A i := by
  let U : Set (Fin n → ℝ) :=
    (A ∩ {x : Fin n → ℝ | x i = 0}) ∪ (A ∩ {x : Fin n → ℝ | x i = 1})
  have hU_bounds : ∀ x ∈ U, 0 ≤ x i ∧ x i ≤ 1 := by
    intro x hx
    rcases hx with hx | hx
    · constructor <;> linarith [hx.2.symm]
    · constructor <;> linarith [hx.2.symm]
  have hU_boundary :
      (U ∩ {x : Fin n → ℝ | x i = 0}) ∪
          (U ∩ {x : Fin n → ℝ | x i = 1}) = U := by
    ext x
    constructor
    · intro hx
      rcases hx with ⟨hxU, -⟩ | ⟨hxU, -⟩
      · exact hxU
      · exact hxU
    · intro hxU
      rcases hxU with hx0 | hx1
      · exact Or.inl ⟨Or.inl hx0, hx0.2⟩
      · exact Or.inr ⟨Or.inr hx1, hx1.2⟩
  have hcoord :
      coordinate_lift_project_hull A i = convexHull ℝ U := by
    rw [coordinate_lift_project_hull_def]
  -- Apply the coordinate normalization to the union of the two boundary slices.
  calc
    coordinate_lift_project_hull (coordinate_lift_project_hull A i) i
        = coordinate_lift_project_hull (convexHull ℝ U) i := by
            rw [hcoord]
    _ = convexHull ℝ ((U ∩ {x : Fin n → ℝ | x i = 0}) ∪
          (U ∩ {x : Fin n → ℝ | x i = 1})) := by
          exact coordinate_lift_project_hull_convexHull_eq_of_coordinate_bounds U i hU_bounds
    _ = convexHull ℝ U := by rw [hU_boundary]
    _ = coordinate_lift_project_hull A i := by
          simpa [hcoord] using hcoord.symm

/-- If `0 ≤ x j ≤ 1` holds on `P`, then the coordinate hull `P_j` agrees with the split
polyhedron for the coordinate split `(e^j, 0)`. -/
theorem coordinate_lift_project_hull_eq_split_polyhedron_of_bounds
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Finset (Fin n))
    (j : Fin n)
    (hj : j ∈ I)
    (hbox :
      ∀ x : Fin n → ℝ, x ∈ primal_feasible_region A b → 0 ≤ x j ∧ x j ≤ 1) :
    coordinate_lift_project_hull (primal_feasible_region A b) j =
      split_polyhedron A b (Split.coordinate I j hj) := by
  have hlower :
      split_branch_lower
          (primal_feasible_region A b) (Split.coordinate I j hj).π (Split.coordinate I j hj).π0 =
        primal_feasible_region A b ∩ {x : Fin n → ℝ | x j = 0} := by
    ext x
    constructor
    · intro hx
      rw [mem_split_branch_lower_iff] at hx
      rcases hx with ⟨hxP, hxle⟩
      have hxj_bounds := hbox x hxP
      have hxj_le_zero : x j ≤ 0 := by
        simpa [Split.coordinate_dot_eq] using hxle
      exact ⟨hxP, le_antisymm hxj_le_zero hxj_bounds.1⟩
    · rintro ⟨hxP, hxj⟩
      simp at hxj
      rw [mem_split_branch_lower_iff]
      refine ⟨hxP, ?_⟩
      simpa [Split.coordinate_dot_eq] using hxj.le
  have hupper :
      split_branch_upper
          (primal_feasible_region A b) (Split.coordinate I j hj).π (Split.coordinate I j hj).π0 =
        primal_feasible_region A b ∩ {x : Fin n → ℝ | x j = 1} := by
    ext x
    constructor
    · intro hx
      rw [mem_split_branch_upper_iff] at hx
      rcases hx with ⟨hxP, hxle⟩
      have hxj_bounds := hbox x hxP
      have hxj_ge_one : 1 ≤ x j := by
        simpa [Split.coordinate_dot_eq] using hxle
      exact ⟨hxP, le_antisymm hxj_bounds.2 hxj_ge_one⟩
    · rintro ⟨hxP, hxj⟩
      simp at hxj
      rw [mem_split_branch_upper_iff]
      refine ⟨hxP, ?_⟩
      simpa [Split.coordinate_dot_eq] using hxj.symm.le
  unfold coordinate_lift_project_hull split_polyhedron split_hull
  rw [hlower, hupper]

/-- An inequality `α x ≤ β` is a lift-and-project inequality for
`P` relative to `I` if it is valid for `P_j` for some `j ∈ I`. -/
@[expose] def IsLiftProjectInequality
    (P : Set (Fin n → ℝ))
    (I : Finset (Fin n))
    (α : Fin n → ℝ)
    (β : ℝ) : Prop :=
  ∃ j ∈ I, is_valid_inequality (coordinate_lift_project_hull P j) α β

/-- A lift-and-project inequality is exactly an inequality valid on one coordinate
lift-and-project hull `P_j` with `j ∈ I`. -/
theorem isLiftProjectInequality_iff_exists_valid_on_coordinate_lift_project_hull
    (P : Set (Fin n → ℝ))
    (I : Finset (Fin n))
    (α : Fin n → ℝ)
    (β : ℝ) :
    IsLiftProjectInequality P I α β ↔
      ∃ j ∈ I, is_valid_inequality (coordinate_lift_project_hull P j) α β := by
  rfl

/-- An inequality is lift-and-project exactly when it holds at every point of a coordinate
hull for some `j ∈ I`. -/
theorem isLiftProjectInequality_iff
    (P : Set (Fin n → ℝ))
    (I : Finset (Fin n))
    (α : Fin n → ℝ)
    (β : ℝ) :
    IsLiftProjectInequality P I α β ↔
      ∃ j ∈ I, ∀ ⦃x : Fin n → ℝ⦄, x ∈ coordinate_lift_project_hull P j → α ⬝ᵥ x ≤ β := by
  simp [IsLiftProjectInequality, is_valid_inequality_iff]

/-- The lift-and-project closure of `P` relative to `I` is the
intersection of the coordinate hulls `P_j` over all `j ∈ I`. -/
@[expose] def lift_project_closure
    (P : Set (Fin n → ℝ))
    (I : Finset (Fin n)) : Set (Fin n → ℝ) :=
  ⋂ j : {j // j ∈ I}, coordinate_lift_project_hull P j.1

/-- Membership in the lift-and-project closure means membership in every coordinate hull `P_j`
with `j ∈ I`. -/
@[simp] theorem mem_lift_project_closure_iff
    (P : Set (Fin n → ℝ))
    (I : Finset (Fin n))
    (x : Fin n → ℝ) :
    x ∈ lift_project_closure P I ↔
      ∀ j ∈ I, x ∈ coordinate_lift_project_hull P j := by
  simp [lift_project_closure]

/-- For `I = Finset.univ`, the lift-and-project closure is the intersection of all coordinate
lift-and-project hulls. -/
theorem lift_project_closure_univ_eq_iInter_coordinate_lift_project_hull
    (P : Set (Fin n → ℝ)) :
    lift_project_closure P (Finset.univ : Finset (Fin n)) =
      ⋂ j : Fin n, coordinate_lift_project_hull P j := by
  ext x
  simp [lift_project_closure]

section

variable {p : ℕ}

/-- The one-step lift-and-project closure of `P` along the first `p` coordinates. -/
@[expose] def prefix_lift_project_closure
    (hp : p ≤ n)
    (P : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  lift_project_closure P (Finset.univ.image (Fin.castLEEmb hp))

/-- Membership in `prefix_lift_project_closure hp P` means membership in every coordinate
lift-and-project hull attached to the first `p` coordinates. -/
theorem mem_prefix_lift_project_closure_iff
    (hp : p ≤ n)
    (P : Set (Fin n → ℝ))
    (x : Fin n → ℝ) :
    x ∈ prefix_lift_project_closure hp P ↔
      ∀ j : Fin p, x ∈ coordinate_lift_project_hull P (Fin.castLE hp j) := by
  simp [prefix_lift_project_closure, mem_lift_project_closure_iff]

/-- The `k`th lift-and-project closure is obtained by iterating the one-step closure operator
along the first `p` coordinates. -/
@[expose] def kth_lift_project_closure
    (hp : p ≤ n)
    (P : Set (Fin n → ℝ))
    (k : ℕ) : Set (Fin n → ℝ) :=
  Nat.iterate (prefix_lift_project_closure hp) k P

/-- The zeroth lift-and-project closure is the original set `P`. -/
theorem kth_lift_project_closure_zero
    (hp : p ≤ n)
    (P : Set (Fin n → ℝ)) :
    kth_lift_project_closure hp P 0 = P :=
  rfl

/-- The successor lift-and-project closure is the one-step closure of the previous iterate. -/
theorem kth_lift_project_closure_succ
    (hp : p ≤ n)
    (P : Set (Fin n → ℝ))
    (k : ℕ) :
    kth_lift_project_closure hp P (k + 1) =
      prefix_lift_project_closure hp (kth_lift_project_closure hp P k) := by
  simpa [kth_lift_project_closure] using
    Function.iterate_succ_apply' (prefix_lift_project_closure hp) k P

end

/-- The coordinate row selecting the `j`th coordinate. -/
private def coordinateRow
    (j : Fin n) : Fin n → ℝ :=
  fun k ↦ if k = j then 1 else 0

/-- The two auxiliary rows encoding `0 ≤ x j` and `x j ≤ 1`.
-/
private def coordinateBoundRows
    (j : Fin n) : Matrix (Fin 2) (Fin n) ℝ :=
  Matrix.of fun i ↦ if i = 0 then -coordinateRow j else coordinateRow j

/-- The right-hand side `0, 1` for the auxiliary coordinate
bounds. -/
private def coordinateBoundTailRhs : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then 0 else 1

/-- Append the two coordinate-bound rows to the ambient matrix
presentation. -/
private def coordinateBoundMatrix
    (A : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin n) : Matrix (Fin (m + 2)) (Fin n) ℝ :=
  Matrix.of (Fin.append (fun i k ↦ A i k) (fun i k ↦ coordinateBoundRows j i k))

/-- Append the right-hand side `0, 1` for the coordinate
bounds. -/
private def coordinateBoundRhs
    (b : Fin m → ℝ) : Fin (m + 2) → ℝ :=
  Fin.append b coordinateBoundTailRhs

/-- The coordinate row evaluates to the `j`th coordinate. -/
private theorem coordinateRow_dot_eq
    (j : Fin n)
    (x : Fin n → ℝ) :
    coordinateRow j ⬝ᵥ x = x j := by
  -- The indicator row kills every coordinate except the distinguished one.
  simp [coordinateRow, dotProduct]

/-- The negated coordinate row evaluates to `-x j`. -/
private theorem neg_coordinateRow_dot_eq
    (j : Fin n)
    (x : Fin n → ℝ) :
    (-coordinateRow j) ⬝ᵥ x = -x j := by
  -- Negating the coordinate row negates its scalar product with `x`.
  simp [coordinateRow, dotProduct]

/-- The first appended auxiliary row is `-coordinateRow j`. -/
private theorem coordinateBoundMatrix_natAdd_zero
    (A : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin n) :
    coordinateBoundMatrix A j (Fin.natAdd m 0) = -coordinateRow j := by
  ext k
  simp [coordinateBoundMatrix, coordinateBoundRows]

/-- The second appended auxiliary row is `coordinateRow j`. -/
private theorem coordinateBoundMatrix_natAdd_one
    (A : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin n) :
    coordinateBoundMatrix A j (Fin.natAdd m 1) = coordinateRow j := by
  ext k
  simp [coordinateBoundMatrix, coordinateBoundRows]

/-- The first appended right-hand side entry is `0`. -/
private theorem coordinateBoundRhs_natAdd_zero
    (b : Fin m → ℝ) :
    coordinateBoundRhs b (Fin.natAdd m 0) = 0 := by
  simp [coordinateBoundRhs, coordinateBoundTailRhs]

/-- The second appended right-hand side entry is `1`. -/
private theorem coordinateBoundRhs_natAdd_one
    (b : Fin m → ℝ) :
    coordinateBoundRhs b (Fin.natAdd m 1) = 1 := by
  simp [coordinateBoundRhs, coordinateBoundTailRhs]

/-- Evaluating the first appended auxiliary row in
`coordinateBoundMatrix A j *ᵥ x` gives the dot product with `-coordinateRow j`. -/
private theorem coordinateBoundLowerEntry_eq_negCoordinateRowDot
    (A : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin n)
    (x : Fin n → ℝ) :
    (coordinateBoundMatrix A j *ᵥ x) (Fin.natAdd m 0) = (-coordinateRow j) ⬝ᵥ x := by
  -- Evaluate the matrix-vector product at the first auxiliary row, then rewrite that row.
  rw [Matrix.mulVec, coordinateBoundMatrix_natAdd_zero]

/-- The first appended auxiliary row evaluates to `-x j`. -/
private theorem coordinateBoundLowerEntry_eq_negCoord
    (A : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin n)
    (x : Fin n → ℝ) :
    (coordinateBoundMatrix A j *ᵥ x) (Fin.natAdd m 0) = -x j := by
  -- Rewrite the matrix-vector entry before applying the scalar row formula.
  rw [coordinateBoundLowerEntry_eq_negCoordinateRowDot A j x, neg_coordinateRow_dot_eq]

/-- The first appended auxiliary inequality is equivalent to
the lower coordinate bound `0 ≤ x j`. -/
private theorem coordinateBoundLowerRow_nonneg_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (j : Fin n)
    (x : Fin n → ℝ) :
    ((coordinateBoundMatrix A j *ᵥ x) (Fin.natAdd m 0) ≤ coordinateBoundRhs b (Fin.natAdd m 0)) ↔
      0 ≤ x j := by
  -- Normalize the appended auxiliary inequality to the scalar form `-x j ≤ 0`.
  rw [coordinateBoundLowerEntry_eq_negCoord A j x, coordinateBoundRhs_natAdd_zero]
  exact (neg_nonpos : -x j ≤ 0 ↔ 0 ≤ x j)

/-- The augmented matrix presentation is exactly the original
polyhedron together with the coordinate bounds `0 ≤ x j` and `x j ≤ 1`. -/
private theorem mem_coordinateBoundPolyhedron_iff
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (j : Fin n)
    (x : Fin n → ℝ) :
    x ∈ primal_feasible_region (coordinateBoundMatrix A j) (coordinateBoundRhs b) ↔
      x ∈ primal_feasible_region A b ∧ 0 ≤ x j ∧ x j ≤ 1 := by
  rw [mem_primal_feasible_region_iff (coordinateBoundMatrix A j) (coordinateBoundRhs b) x,
    mem_primal_feasible_region_iff A b x]
  constructor
  · intro hx
    refine ⟨?_, ?_, ?_⟩
    · -- The leading block is the original system `A *ᵥ x ≤ b`.
      intro i
      simpa [coordinateBoundMatrix, coordinateBoundRhs, Matrix.mulVec] using hx (Fin.castAdd 2 i)
    · -- The first auxiliary row is `-x j ≤ 0`, which is equivalent to `0 ≤ x j`.
      have hLower := hx (Fin.natAdd m 0)
      exact (coordinateBoundLowerRow_nonneg_iff A b j x).1 hLower
    · -- The second auxiliary row is exactly `x j ≤ 1`.
      have hUpper := hx (Fin.natAdd m 1)
      simpa [Matrix.mulVec, coordinateBoundMatrix_natAdd_one, coordinateBoundRhs_natAdd_one,
        coordinateRow_dot_eq] using hUpper
  · rintro ⟨hxA, hxLower, hxUpper⟩
    -- Reassemble the original inequalities and the two bound rows into one stacked system.
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro i
      simpa [coordinateBoundMatrix, coordinateBoundRhs, Matrix.mulVec] using hxA i
    · intro i
      have hi : i = 0 ∨ i = 1 := by
        fin_cases i <;> simp
      rcases hi with rfl | rfl
      · -- Reuse the normalized lower-row equivalence instead of redoing the scalar arithmetic.
        exact (coordinateBoundLowerRow_nonneg_iff A b j x).2 hxLower
      · simpa [Matrix.mulVec, coordinateBoundMatrix_natAdd_one, coordinateBoundRhs_natAdd_one,
          coordinateRow_dot_eq] using hxUpper

/-- After adjoining the bounds `0 ≤ x j ≤ 1`, the left Balas
split is exactly the coordinate section `x j = 0`. -/
private theorem coordinateSectionZero_eq_splitPolyhedronLeft
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (j : Fin n) :
    primal_feasible_region A b ∩ {x : Fin n → ℝ | x j = 0} =
      split_polyhedron_left
        (coordinateBoundMatrix A j) (coordinateBoundRhs b) (coordinateRow j) 0 := by
  ext x
  constructor
  · rintro ⟨hxP, hxj⟩
    have hxj_eq : x j = 0 := by
      simpa using hxj
    rw [mem_split_polyhedron_left_iff,
      ← mem_primal_feasible_region_iff (coordinateBoundMatrix A j) (coordinateBoundRhs b) x,
      mem_coordinateBoundPolyhedron_iff, coordinateRow_dot_eq]
    refine ⟨⟨hxP, ?_, ?_⟩, ?_⟩
    · simp [hxj_eq]
    · simp [hxj_eq]
    · simp [hxj_eq]
  · intro hx
    rw [mem_split_polyhedron_left_iff,
      ← mem_primal_feasible_region_iff (coordinateBoundMatrix A j) (coordinateBoundRhs b) x,
      mem_coordinateBoundPolyhedron_iff, coordinateRow_dot_eq] at hx
    rcases hx with ⟨⟨hxP, hxLower, _hxUpper⟩, hxZero⟩
    -- The auxiliary lower bound and the split inequality force `x j = 0`.
    exact ⟨hxP, le_antisymm hxZero hxLower⟩

/-- After adjoining the bounds `0 ≤ x j ≤ 1`, the right
Balas split is exactly the coordinate section `x j = 1`. -/
private theorem coordinateSectionOne_eq_splitPolyhedronRight
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (j : Fin n) :
    primal_feasible_region A b ∩ {x : Fin n → ℝ | x j = 1} =
      split_polyhedron_right
        (coordinateBoundMatrix A j) (coordinateBoundRhs b) (coordinateRow j) 1 := by
  ext x
  constructor
  · rintro ⟨hxP, hxj⟩
    have hxj_eq : x j = 1 := by
      simpa using hxj
    rw [mem_split_polyhedron_right_iff,
      ← mem_primal_feasible_region_iff (coordinateBoundMatrix A j) (coordinateBoundRhs b) x,
      mem_coordinateBoundPolyhedron_iff, coordinateRow_dot_eq]
    refine ⟨⟨hxP, ?_, ?_⟩, ?_⟩
    · simp [hxj_eq]
    · simp [hxj_eq]
    · simp [hxj_eq]
  · intro hx
    rw [mem_split_polyhedron_right_iff,
      ← mem_primal_feasible_region_iff (coordinateBoundMatrix A j) (coordinateBoundRhs b) x,
      mem_coordinateBoundPolyhedron_iff, coordinateRow_dot_eq] at hx
    rcases hx with ⟨⟨hxP, _hxLower, hxUpper⟩, hxOne⟩
    -- The ambient upper bound and the split inequality force `x j = 1`.
    exact ⟨hxP, le_antisymm hxUpper hxOne⟩

/-- Inserting one index splits the lift-and-project closure
into the new coordinate hull intersected with the smaller closure. -/
private theorem lift_project_closure_insert
    (P : Set (Fin n → ℝ))
    (I : Finset (Fin n))
    (j : Fin n)
    (hj : j ∉ I) :
    lift_project_closure P (insert j I) = coordinate_lift_project_hull P j ∩ lift_project_closure P I := by
  ext x
  rw [mem_lift_project_closure_iff, Set.mem_inter_iff, mem_lift_project_closure_iff]
  constructor
  · intro hx
    refine ⟨hx j (Finset.mem_insert_self j I), ?_⟩
    intro k hk
    exact hx k (Finset.mem_insert_of_mem hk)
  · rintro ⟨hxj, hxI⟩ k hk
    rcases Finset.mem_insert.mp hk with rfl | hkI
    · exact hxj
    · exact hxI k hkI

/-- The coordinate lift-and-project hull of a matrix polyhedron is again a polyhedron. -/
theorem coordinate_lift_project_hull_is_polyhedron
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (j : Fin n) :
    is_polyhedron (coordinate_lift_project_hull (primal_feasible_region A b) j) := by
  -- Adjoin the coordinate bounds so that the two sections become the Balas split pieces.
  simpa [coordinate_lift_project_hull, coordinateSectionZero_eq_splitPolyhedronLeft,
    coordinateSectionOne_eq_splitPolyhedronRight] using
    convexHull_split_polyhedra_is_polyhedron
      (coordinateBoundMatrix A j) (coordinateBoundRhs b) (coordinateRow j) 0 1

/-- If `P = {x : ℝ^n | A x ≤ b}`, then its lift-and-project closure
relative to `I` is a polyhedron. -/
theorem lift_project_closure_is_polyhedron
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Finset (Fin n)) :
    is_polyhedron (lift_project_closure (primal_feasible_region A b) I) := by
  induction I using Finset.induction_on with
  | empty =>
      -- The empty lift-and-project closure is the whole ambient space.
      refine (is_polyhedron_iff).2 ?_
      refine ⟨0, 0, 0, ?_⟩
      ext x
      simp [lift_project_closure, primal_feasible_region]
  | @insert j I hj ih =>
      -- Split off the new coordinate hull and use closure of polyhedra under intersection.
      rw [lift_project_closure_insert (primal_feasible_region A b) I j hj]
      exact is_polyhedron.inter (coordinate_lift_project_hull_is_polyhedron A b j) ih

/-- If `0 ≤ x_j ≤ 1` holds on
`P = {x : ℝ^n | A x ≤ b}` for every `j ∈ I`, the split closure of `P` is contained in its
lift-and-project closure. -/
theorem splitClosure_subset_lift_project_closure
    (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ)
    (I : Finset (Fin n))
    (hbox :
      ∀ x : Fin n → ℝ, x ∈ primal_feasible_region A b → ∀ j ∈ I, 0 ≤ x j ∧ x j ≤ 1) :
    splitClosure A b I ⊆ lift_project_closure (primal_feasible_region A b) I := by
  intro x hx
  rw [mem_lift_project_closure_iff]
  intro j hj
  have hxsplit : x ∈ split_polyhedron A b (Split.coordinate I j hj) := by
    rw [mem_splitClosure_iff] at hx
    exact hx.2 (Split.coordinate I j hj)
  simpa [coordinate_lift_project_hull_eq_split_polyhedron_of_bounds A b I j hj
    (fun x hxP ↦ hbox x hxP j hj)] using hxsplit
