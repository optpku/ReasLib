/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.MetricSpace.DistanceToSets
public import ReasLib.Set.Lattice
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Maximum distance to a finite family of sets

The maximum-distance objective takes the largest point-to-set distance over a
nonempty finite index type. It agrees with the indexed supremum of these
distances and is 1-Lipschitz. When the sets are closed and have a common point,
the objective has minimum zero and its minimizers are exactly their intersection.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 8.
-/

universe u v

@[expose] public section

noncomputable section

variable {ι : Type v} {α : Type u} [Fintype ι] [Nonempty ι] [PseudoMetricSpace α]

/-- The finite maximum of the distances from a point to a nonempty finite family of sets. -/
def convex_feasibility_max_distance (S : ι → Set α) : α → ℝ :=
  fun x ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Metric.infDist x (S i))

/-- Evaluating the maximum-distance objective gives the finite maximum of the point-to-set distances. -/
@[simp] theorem convex_feasibility_max_distance_apply (S : ι → Set α) (x : α) :
    convex_feasibility_max_distance S x =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Metric.infDist x (S i)) := by
  rfl

/-- The finite maximum of point-to-set distances is nonnegative. -/
theorem convex_feasibility_max_distance_nonneg (S : ι → Set α) (x : α) :
    0 ≤ convex_feasibility_max_distance S x := by
  rw [convex_feasibility_max_distance_apply]
  obtain ⟨i, hi⟩ := (Finset.univ_nonempty : (Finset.univ : Finset ι).Nonempty)
  exact le_trans
    (Metric.infDist_nonneg (x := x) (s := S i))
    (Finset.le_sup' (s := (Finset.univ : Finset ι)) (f := fun j ↦ Metric.infDist x (S j)) hi)

/-- The maximum-distance objective vanishes at every point in the intersection of the sets. -/
theorem convex_feasibility_max_distance_eq_zero_of_mem_iInter
    (S : ι → Set α) {x : α} (hx : x ∈ ⋂ i, S i) :
    convex_feasibility_max_distance S x = 0 := by
  rw [convex_feasibility_max_distance_apply]
  refine Finset.sup'_eq_of_forall
    (s := (Finset.univ : Finset ι))
    (H := Finset.univ_nonempty)
    (f := fun i ↦ Metric.infDist x (S i))
    (a := 0) ?_
  intro i hi
  exact Metric.infDist_zero_of_mem ((Set.mem_iInter.mp hx) i)

/-- For closed sets with nonempty total intersection, a zero maximum-distance value implies
membership in their intersection. -/
theorem mem_iInter_of_convex_feasibility_max_distance_eq_zero
    {S : ι → Set α} (hclosed : ∀ i, IsClosed (S i)) (hinter : (⋂ i, S i).Nonempty) {x : α}
    (hx0 : convex_feasibility_max_distance S x = 0) :
    x ∈ ⋂ i, S i := by
  rw [Set.mem_iInter]
  intro i
  have hi : i ∈ (Finset.univ : Finset ι) := by
    simp
  have hi_le : Metric.infDist x (S i) ≤ convex_feasibility_max_distance S x := by
    rw [convex_feasibility_max_distance_apply]
    exact Finset.le_sup' (s := (Finset.univ : Finset ι)) (f := fun j ↦ Metric.infDist x (S j)) hi
  have hi_eq_zero : Metric.infDist x (S i) = 0 := by
    apply le_antisymm
    · rw [hx0] at hi_le
      exact hi_le
    · exact Metric.infDist_nonneg (x := x) (s := S i)
  exact ((hclosed i).mem_iff_infDist_zero (set_nonempty_of_nonempty_iInter hinter i)).2 hi_eq_zero

/-- For a finite nonempty family of closed sets with nonempty intersection, the global minimizers
of the maximum-distance objective are exactly the points in the intersection. -/
theorem isMinOn_convex_feasibility_max_distance_iff_mem_iInter
    {S : ι → Set α} (hclosed : ∀ i, IsClosed (S i)) (hinter : (⋂ i, S i).Nonempty) {x : α} :
    IsMinOn (convex_feasibility_max_distance S) Set.univ x ↔ x ∈ ⋂ i, S i := by
  constructor
  · intro hxmin
    rcases hinter with ⟨y, hy⟩
    have hx_le : convex_feasibility_max_distance S x ≤ convex_feasibility_max_distance S y := by
      exact (isMinOn_univ_iff (f := convex_feasibility_max_distance S) (a := x)).1 hxmin y
    have hx_le_zero : convex_feasibility_max_distance S x ≤ 0 := by
      rw [convex_feasibility_max_distance_eq_zero_of_mem_iInter S hy] at hx_le
      exact hx_le
    have hx0 : convex_feasibility_max_distance S x = 0 := by
      exact le_antisymm hx_le_zero (convex_feasibility_max_distance_nonneg S x)
    exact mem_iInter_of_convex_feasibility_max_distance_eq_zero hclosed ⟨y, hy⟩ hx0
  · intro hx
    rw [isMinOn_univ_iff]
    intro y
    rw [convex_feasibility_max_distance_eq_zero_of_mem_iInter S hx]
    exact convex_feasibility_max_distance_nonneg S y

/-- The finite maximum of point-to-set distances equals their pointwise indexed supremum. -/
theorem convex_feasibility_max_distance_eq_max_distance_to_sets (S : ι → Set α) :
    convex_feasibility_max_distance S = max_distance_to_sets S := by
  funext x
  rw [convex_feasibility_max_distance_apply, max_distance_to_sets_eq_sup'_univ]

/-- The finite maximum of point-to-set distances is globally Lipschitz with constant one. -/
theorem lipschitzWith_convex_feasibility_max_distance {S : ι → Set α} :
    LipschitzWith 1 (convex_feasibility_max_distance S) := by
  rw [convex_feasibility_max_distance_eq_max_distance_to_sets]
  exact lipschitzWith_max_distance_to_sets S

/-- A nonempty total intersection gives optimal value zero for the maximum-distance objective. -/
theorem sInf_range_convex_feasibility_max_distance_eq_zero
    (S : ι → Set α) (hnonempty : (⋂ i, S i).Nonempty) :
    sInf (Set.range (convex_feasibility_max_distance S)) = 0 := by
  rcases hnonempty with ⟨x, hx⟩
  have hzero_mem : 0 ∈ Set.range (convex_feasibility_max_distance S) := by
    -- A feasible point from the total intersection realizes the value `0`.
    exact ⟨x, convex_feasibility_max_distance_eq_zero_of_mem_iInter S hx⟩
  have hbounded : BddBelow (Set.range (convex_feasibility_max_distance S)) := by
    -- Nonnegativity of each distance term makes `0` a global lower bound for the range.
    refine ⟨0, ?_⟩
    intro y hy
    rcases hy with ⟨z, rfl⟩
    exact convex_feasibility_max_distance_nonneg S z
  refine le_antisymm ?_ ?_
  · -- The feasible witness places `0` inside the range, so the infimum is at most `0`.
    exact csInf_le hbounded hzero_mem
  · -- The lower bound `0` on the whole range pushes the infimum back above `0`.
    refine le_csInf ?_ ?_
    · exact ⟨0, hzero_mem⟩
    · intro y hy
      rcases hy with ⟨z, rfl⟩
      exact convex_feasibility_max_distance_nonneg S z

end
