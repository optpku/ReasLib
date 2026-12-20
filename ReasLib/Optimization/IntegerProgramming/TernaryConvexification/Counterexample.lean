/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.TernaryConvexification
public import ReasLib.Optimization.LinearProgramming
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Algebra.CharP.Invertible
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Order dependence of ternary convexification

A two-dimensional polyhedron exhibits two failures of sequential ternary
convexification. Its only feasible point in `{0, 1, 2}²` is the origin, but
convexifying the coordinate slices at `0`, `1`, and `2` first in coordinate
`0` and then in coordinate `1` retains the point `(1 / 2, 1)`. Convexifying in
reverse order excludes that point.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 5.6.
-/

open scoped Matrix

public section

namespace ReasLib.Optimization.IntegerProgramming.TernaryConvexification.Counterexample

/-- The constraint matrix `A` in the two-coordinate system `Ax ≥ b`, with rows
`(1, 0)`, `(-3, 2)`, and `(2, -2)`. -/
@[expose] def constraintMatrix : Matrix (Fin 3) (Fin 2) ℝ :=
  !![(1 : ℝ), 0;
    -3, 2;
    2, -2]

/-- The right-hand side `b = (0, 0, -1)` in the two-coordinate system `Ax ≥ b`. -/
@[expose] def constraintRhs : Fin 3 → ℝ :=
  ![(0 : ℝ), 0, -1]

/-- The polyhedron cut out by `Ax ≥ b` for the given example matrix and right-hand side.
The first two rows imply that both coordinates are nonnegative. -/
@[expose] def polyhedron : Set (Fin 2 → ℝ) :=
  _root_.primal_feasible_region (-constraintMatrix) (-constraintRhs)

/-- The three rows of the example system are equivalent to `0 ≤ x₀`, `3 x₀ ≤ 2 x₁`,
and `2 x₁ ≤ 2 x₀ + 1`. -/
theorem mem_polyhedron_iff
    (x : Fin 2 → ℝ) :
    x ∈ polyhedron ↔
      0 ≤ x 0 ∧ 3 * x 0 ≤ 2 * x 1 ∧ 2 * x 1 ≤ 2 * x 0 + 1 := by
  rw [polyhedron, _root_.mem_primal_feasible_region_iff (-constraintMatrix) (-constraintRhs) x]
  constructor
  · intro hx
    have h0 : -x 0 ≤ 0 := by
      simpa [constraintMatrix, constraintRhs, dotProduct,
        Fin.sum_univ_two] using hx 0
    have h1 : 3 * x 0 - 2 * x 1 ≤ 0 := by
      simpa [constraintMatrix, constraintRhs, dotProduct,
        Fin.sum_univ_two] using hx 1
    have h2 : -2 * x 0 + 2 * x 1 ≤ 1 := by
      simpa [constraintMatrix, constraintRhs, dotProduct,
        Fin.sum_univ_two] using hx 2
    refine ⟨?_, ?_, ?_⟩
    · linarith
    · linarith
    · linarith
  · rintro ⟨hx0, hineq1, hineq2⟩ i
    fin_cases i
    · have h0 : -x 0 ≤ 0 := by
        linarith
      simpa [constraintMatrix, constraintRhs, dotProduct,
        Fin.sum_univ_two] using h0
    · have h1 : 3 * x 0 - 2 * x 1 ≤ 0 := by
        linarith
      simpa [constraintMatrix, constraintRhs, dotProduct,
        Fin.sum_univ_two] using h1
    · have h2 : -2 * x 0 + 2 * x 1 ≤ 1 := by
        linarith
      simpa [constraintMatrix, constraintRhs, dotProduct,
        Fin.sum_univ_two] using h2

/-- The coordinate schedule that visits `1` before `0`. -/
@[expose] def reverseOrder : Fin 2 → Fin 2 :=
  ![(1 : Fin 2), 0]

/-- The point `(1 / 2, 1)` that separates the two-step forward iterate from
both the hull of the ternary-feasible points and the reverse iterate. -/
private noncomputable def separatingWitness : Fin 2 → ℝ :=
  ![((1 : ℝ) / 2), 1]

/-- The point `(0, 1 / 2)` in the `x₀ = 0` slice of the example
polyhedron. -/
private noncomputable def zeroSlicePoint : Fin 2 → ℝ :=
  ![(0 : ℝ), (1 : ℝ) / 2]

/-- The point `(1, 3 / 2)` in the `x₀ = 1` slice of the example
polyhedron. -/
private noncomputable def oneSlicePoint : Fin 2 → ℝ :=
  ![(1 : ℝ), (3 : ℝ) / 2]

/-- The origin point in `Fin 2 → ℝ`. -/
private def originPoint : Fin 2 → ℝ :=
  ![(0 : ℝ), 0]

/-- The reverse first-step invariant
`x 0 ≤ 2 / 3 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 * x 0`. -/
private def reverseCoordinateBoundSet : Set (Fin 2 → ℝ) :=
  {x : Fin 2 → ℝ | x 0 ≤ (2 : ℝ) / 3 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 * x 0}

/-- The point `zeroSlicePoint` satisfies the example polyhedron
inequalities. -/
private lemma zeroSlicePoint_mem_polyhedron :
    zeroSlicePoint ∈ polyhedron := by
  -- Convert membership to the explicit scalar inequalities of the example.
  refine (mem_polyhedron_iff zeroSlicePoint).2 ?_
  norm_num [zeroSlicePoint]

/-- The point `oneSlicePoint` satisfies the example polyhedron
inequalities. -/
private lemma oneSlicePoint_mem_polyhedron :
    oneSlicePoint ∈ polyhedron := by
  -- Convert membership to the explicit scalar inequalities of the example.
  refine (mem_polyhedron_iff oneSlicePoint).2 ?_
  norm_num [oneSlicePoint]

/-- The separating witness is the midpoint of the two explicit
first-step slice points. -/
private lemma separatingWitness_eq_midpoint :
    separatingWitness = midpoint ℝ zeroSlicePoint oneSlicePoint := by
  -- Compare both coordinates of the explicit vectors.
  rw [midpoint_eq_smul_add, invOf_eq_inv]
  ext i
  fin_cases i <;> norm_num [separatingWitness, zeroSlicePoint, oneSlicePoint]

/-- The separating witness already lies in the first forward ternary
convexification step. -/
private lemma separatingWitness_mem_firstStep :
    separatingWitness ∈
      sequentialIter (Nat.le_refl 2)
        polyhedron (by decide : 1 ≤ 2) := by
  -- Unfold the first recursive step to the ternary hull in coordinate `0`.
  rw [sequentialIter_succ
    (hpn := Nat.le_refl 2) (P := polyhedron) (t := 0)
    (by decide : 0 + 1 ≤ 2)]
  rw [coordinateHull_def]
  simp only [Fin.castLE, Fin.mk_zero, Fin.isValue]
  -- Place the witness on the segment joining two explicit generator points.
  have hZeroCoord : zeroSlicePoint 0 = 0 := by
    norm_num [zeroSlicePoint]
  have hZeroMem :
      zeroSlicePoint ∈
        (((polyhedron ∩ {x : Fin 2 → ℝ | x 0 = 0}) ∪
          (polyhedron ∩ {x : Fin 2 → ℝ | x 0 = 1})) ∪
          (polyhedron ∩ {x : Fin 2 → ℝ | x 0 = 2})) := by
    exact Or.inl (Or.inl ⟨zeroSlicePoint_mem_polyhedron, hZeroCoord⟩)
  have hOneCoord : oneSlicePoint 0 = 1 := by
    norm_num [oneSlicePoint]
  have hOneMem :
      oneSlicePoint ∈
        (((polyhedron ∩ {x : Fin 2 → ℝ | x 0 = 0}) ∪
          (polyhedron ∩ {x : Fin 2 → ℝ | x 0 = 1})) ∪
          (polyhedron ∩ {x : Fin 2 → ℝ | x 0 = 2})) := by
    exact Or.inl (Or.inr ⟨oneSlicePoint_mem_polyhedron, hOneCoord⟩)
  have hSegment :
      separatingWitness ∈ segment ℝ zeroSlicePoint oneSlicePoint := by
    rw [separatingWitness_eq_midpoint]
    exact midpoint_mem_segment (𝕜 := ℝ) zeroSlicePoint oneSlicePoint
  exact (segment_subset_convexHull hZeroMem hOneMem) hSegment

/-- The separating witness lies in the two-step forward ternary
sequential convexification. -/
private lemma separatingWitness_mem_forwardIter :
    separatingWitness ∈
      sequentialIter (Nat.le_refl 2)
        polyhedron (Nat.le_refl 2) := by
  -- Unfold the second recursive step to the ternary hull in coordinate `1`.
  rw [sequentialIter_succ
    (hpn := Nat.le_refl 2) (P := polyhedron) (t := 1)
    (by decide : 1 + 1 ≤ 2)]
  rw [coordinateHull_def]
  simp only [Fin.castLE, Fin.mk_one, Fin.isValue]
  -- The witness itself lies in the `x₁ = 1` generator slice of the second hull.
  have hFirst :
      separatingWitness ∈
        sequentialIter (Nat.le_refl 2)
          polyhedron (by decide : 1 ≤ 2) :=
    separatingWitness_mem_firstStep
  have hWitnessCoord : separatingWitness 1 = 1 := by
    norm_num [separatingWitness]
  have hSlice :
      separatingWitness ∈
        (((sequentialIter (Nat.le_refl 2)
            polyhedron (by decide : 1 ≤ 2)) ∩
            {x : Fin 2 → ℝ | x 1 = 0}) ∪
          ((sequentialIter (Nat.le_refl 2)
            polyhedron (by decide : 1 ≤ 2)) ∩
            {x : Fin 2 → ℝ | x 1 = 1})) ∪
          ((sequentialIter (Nat.le_refl 2)
            polyhedron (by decide : 1 ≤ 2)) ∩
            {x : Fin 2 → ℝ | x 1 = 2}) := by
    exact Or.inl (Or.inr ⟨hFirst, hWitnessCoord⟩)
  exact subset_convexHull ℝ _ hSlice

/-- Every feasible point of
`fullPrefixPoints (Nat.le_refl 2) polyhedron` is the origin. -/
private lemma fullPrefixPoints_subset_origin :
    fullPrefixPoints (Nat.le_refl 2) polyhedron ⊆
      ({originPoint} : Set (Fin 2 → ℝ)) := by
  intro x hx
  -- Reduce feasible ternary points to the explicit inequalities and ternary coordinate cases.
  rcases (mem_fullPrefixPoints_iff (Nat.le_refl 2) polyhedron x).1 hx with
    ⟨hxP, hxT⟩
  rcases (mem_polyhedron_iff x).1 hxP with ⟨_, hineq1, hineq2⟩
  have hx0Cases : x 0 = 0 ∨ x 0 = 1 ∨ x 0 = 2 := by
    simpa using hxT 0
  have hx1Cases : x 1 = 0 ∨ x 1 = 1 ∨ x 1 = 2 := by
    simpa using hxT 1
  have hx0 : x 0 = 0 := by
    rcases hx0Cases with hx0 | hx0 | hx0
    · exact hx0
    · exfalso
      rcases hx1Cases with hx1 | hx1 | hx1 <;> linarith
    · exfalso
      rcases hx1Cases with hx1 | hx1 | hx1 <;> linarith
  have hx1 : x 1 = 0 := by
    have hx1_upper : 2 * x 1 ≤ 1 := by
      linarith
    rcases hx1Cases with hx1 | hx1 | hx1
    · exact hx1
    · exfalso
      linarith
    · exfalso
      linarith
  -- Reassemble the point from its two coordinates.
  have hxEq : x = originPoint := by
    ext i
    fin_cases i <;> simp [originPoint, hx0, hx1]
  simp [hxEq]

/-- The reverse first-step invariant region is convex. -/
private lemma convex_reverseCoordinateBoundSet :
    Convex ℝ reverseCoordinateBoundSet := by
  let π₀ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  let π₁ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
  let L : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := π₁ - (2 : ℝ) • π₀
  -- Express each inequality as a convex halfspace and then intersect them.
  have h0 : Convex ℝ {x : Fin 2 → ℝ | x 0 ≤ (2 : ℝ) / 3} := by
    simpa [π₀] using convex_halfSpace_le π₀.isLinear ((2 : ℝ) / 3)
  have h1 : Convex ℝ {x : Fin 2 → ℝ | 0 ≤ x 1} := by
    simpa [π₁] using convex_halfSpace_ge π₁.isLinear (0 : ℝ)
  have h2 : Convex ℝ {x : Fin 2 → ℝ | x 1 - 2 * x 0 ≤ 0} := by
    simpa [L, π₀, π₁, sub_eq_add_neg, two_mul, add_comm, add_left_comm, add_assoc,
      mul_comm, mul_left_comm, mul_assoc] using convex_halfSpace_le L.isLinear (0 : ℝ)
  have hEq :
      reverseCoordinateBoundSet =
        ({x : Fin 2 → ℝ | x 0 ≤ (2 : ℝ) / 3} ∩
          ({x : Fin 2 → ℝ | 0 ≤ x 1} ∩
            {x : Fin 2 → ℝ | x 1 - 2 * x 0 ≤ 0})) := by
    ext x
    constructor
    · intro hx
      rw [reverseCoordinateBoundSet] at hx
      rcases hx with ⟨hx0, hx1_nonneg, hx1_le⟩
      refine ⟨hx0, ⟨hx1_nonneg, ?_⟩⟩
      simpa using sub_nonpos.mpr hx1_le
    · intro hx
      rcases hx with ⟨hx0, hxrest⟩
      rcases hxrest with ⟨hx1_nonneg, hxdiff⟩
      have hx0' : x 0 ≤ (2 : ℝ) / 3 := by
        simpa using hx0
      have hx1_nonneg' : 0 ≤ x 1 := by
        simpa using hx1_nonneg
      have hxdiff' : x 1 - 2 * x 0 ≤ 0 := by
        simpa using hxdiff
      rw [reverseCoordinateBoundSet]
      exact ⟨hx0', hx1_nonneg', sub_nonpos.mp hxdiff'⟩
  rw [hEq]
  exact h0.inter (h1.inter h2)

/-- After convexifying first in coordinate `1`, every point satisfies
`x 0 ≤ 2 / 3 ∧ 0 ≤ x 1 ∧ x 1 ≤ 2 * x 0`. -/
private lemma reverseFirstStep_subset_coordinateBounds :
    orderedIter
        polyhedron
        reverseOrder
        (by decide : 1 ≤ 2) ⊆ reverseCoordinateBoundSet := by
  -- Unfold the first reverse step to the ternary hull in coordinate `1`.
  rw [orderedIter_succ
    (P := polyhedron)
    (σ := reverseOrder) (t := 0)
    (by decide : 0 + 1 ≤ 2)]
  rw [coordinateHull_def]
  simp only [reverseOrder]
  -- Check the invariant on the three generator slices and lift it through convexity.
  refine convexHull_min ?_ convex_reverseCoordinateBoundSet
  intro x hx
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq] at hx
  rcases hx with hx | hx
  · rcases hx with hx | hx
    · rcases hx with ⟨hxP, hx1eq⟩
      have hx1eq' : x 1 = 0 := by
        simpa [reverseOrder] using hx1eq
      rcases (mem_polyhedron_iff x).1 hxP with
        ⟨hx0_nonneg, hineq1, _⟩
      have hx0 : x 0 = 0 := by
        linarith
      refine ⟨?_, ?_, ?_⟩
      · linarith
      · linarith
      · linarith
    · rcases hx with ⟨hxP, hx1eq⟩
      have hx1eq' : x 1 = 1 := by
        simpa [reverseOrder] using hx1eq
      rcases (mem_polyhedron_iff x).1 hxP with
        ⟨_, hineq1, hineq2⟩
      refine ⟨?_, ?_, ?_⟩
      · linarith
      · linarith
      · linarith
  · rcases hx with ⟨hxP, hx1eq⟩
    have hx1eq' : x 1 = 2 := by
      simpa [reverseOrder] using hx1eq
    rcases (mem_polyhedron_iff x).1 hxP with
      ⟨_, hineq1, hineq2⟩
    exfalso
    linarith

/-- The reverse two-step ternary convexification is contained in the
singleton `{originPoint}`. -/
private lemma reverseIter_subset_origin :
    orderedIter
        polyhedron
        reverseOrder
        (Nat.le_refl 2) ⊆ ({originPoint} : Set (Fin 2 → ℝ)) := by
  -- Unfold the second reverse step to the ternary hull in coordinate `0`.
  rw [orderedIter_succ
    (P := polyhedron)
    (σ := reverseOrder) (t := 1)
    (by decide : 1 + 1 ≤ 2)]
  rw [coordinateHull_def]
  simp only [reverseOrder]
  -- The first-step bounds kill the `x₀ = 1` and `x₀ = 2` slices and collapse `x₀ = 0` to the origin.
  refine convexHull_min ?_ (convex_singleton originPoint)
  intro x hx
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq] at hx
  rcases hx with hx | hx
  · rcases hx with hx | hx
    · rcases hx with ⟨hxFirst, hx0eq⟩
      have hx0eq' : x 0 = 0 := by
        simpa [reverseOrder] using hx0eq
      have hxBounds : x ∈ reverseCoordinateBoundSet := reverseFirstStep_subset_coordinateBounds hxFirst
      rw [reverseCoordinateBoundSet] at hxBounds
      rcases hxBounds with ⟨_, hx1_nonneg, hx1_le⟩
      have hx1eq : x 1 = 0 := by
        linarith
      have hxEq : x = originPoint := by
        ext i
        fin_cases i <;> simp [originPoint, hx0eq', hx1eq]
      simp [hxEq]
    · rcases hx with ⟨hxFirst, hx0eq⟩
      have hx0eq' : x 0 = 1 := by
        simpa [reverseOrder] using hx0eq
      have hxBounds : x ∈ reverseCoordinateBoundSet := reverseFirstStep_subset_coordinateBounds hxFirst
      rw [reverseCoordinateBoundSet] at hxBounds
      rcases hxBounds with ⟨hx0_le, _, _⟩
      exfalso
      linarith
  · rcases hx with ⟨hxFirst, hx0eq⟩
    have hx0eq' : x 0 = 2 := by
      simpa [reverseOrder] using hx0eq
    have hxBounds : x ∈ reverseCoordinateBoundSet := reverseFirstStep_subset_coordinateBounds hxFirst
    rw [reverseCoordinateBoundSet] at hxBounds
    rcases hxBounds with ⟨hx0_le, _, _⟩
    exfalso
    linarith

/-- Convexifying the example polyhedron in coordinate `0` and then in coordinate `1` gives
a set unequal to the convex hull of its `{0, 1, 2}²` feasible points. The two-step
iterate contains `(1 / 2, 1)`, while every ternary-feasible point is the origin. -/
theorem sequentialIter_ne_convexHull_fullPrefixPoints :
    sequentialIter (Nat.le_refl 2)
      polyhedron (Nat.le_refl 2) ≠
        convexHull ℝ (fullPrefixPoints (Nat.le_refl 2) polyhedron) := by
  intro hEq
  -- The explicit witness belongs to the forward ternary iterate.
  have hForward :
      separatingWitness ∈
        sequentialIter (Nat.le_refl 2)
          polyhedron (Nat.le_refl 2) :=
    separatingWitness_mem_forwardIter
  have hHull :
      separatingWitness ∈
        convexHull ℝ (fullPrefixPoints (Nat.le_refl 2) polyhedron) := by
    simpa [hEq] using hForward
  -- Every ternary feasible point, and hence its convex hull, collapses to the origin.
  have hHullSubset :
      convexHull ℝ (fullPrefixPoints (Nat.le_refl 2) polyhedron) ⊆
        ({originPoint} : Set (Fin 2 → ℝ)) := by
    refine convexHull_min fullPrefixPoints_subset_origin (convex_singleton originPoint)
  have hOrigin : separatingWitness ∈ ({originPoint} : Set (Fin 2 → ℝ)) :=
    hHullSubset hHull
  simp [separatingWitness, originPoint] at hOrigin

/-- For the example polyhedron, ternary convexification in coordinate `0` followed by
coordinate `1` differs from convexification in the order `(1, 0)`. The point
`(1 / 2, 1)` survives the forward order, while the reverse iterate lies in the origin singleton. -/
theorem forwardIter_ne_reverseIter :
    sequentialIter (Nat.le_refl 2)
      polyhedron (Nat.le_refl 2) ≠
        orderedIter
          polyhedron
          reverseOrder
          (Nat.le_refl 2) := by
  intro hEq
  -- Reuse the same separating witness from the forward-order counterexample.
  have hForward :
      separatingWitness ∈
        sequentialIter (Nat.le_refl 2)
          polyhedron (Nat.le_refl 2) :=
    separatingWitness_mem_forwardIter
  have hReverse :
      separatingWitness ∈
        orderedIter
          polyhedron
          reverseOrder
          (Nat.le_refl 2) := by
    simpa [hEq] using hForward
  -- The reverse-order iterate is contained in the singleton `{originPoint}`.
  have hOrigin : separatingWitness ∈ ({originPoint} : Set (Fin 2 → ℝ)) :=
    reverseIter_subset_origin hReverse
  simp [separatingWitness, originPoint] at hOrigin

end ReasLib.Optimization.IntegerProgramming.TernaryConvexification.Counterexample
