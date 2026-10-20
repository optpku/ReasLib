module

public import Mathlib.Order.ConditionallyCompleteLattice.Finset
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Data.Fintype.Basic

universe u v

@[expose] public section

section

open Metric

variable {α : Type u} [PseudoMetricSpace α]
variable {ι : Type v} [Finite ι] [Nonempty ι]

/-- The pointwise indexed supremum of the distance functions of a family of sets. -/
noncomputable def max_distance_to_sets (S : ι → Set α) : α → ℝ :=
  fun x ↦ ⨆ i, Metric.infDist x (S i)

omit [Finite ι] [Nonempty ι] in
/-- The supremum of the distance functions evaluates to the indexed supremum of their values. -/
theorem max_distance_to_sets_eq_iSup (S : ι → Set α) (x : α) :
    max_distance_to_sets S x = ⨆ i, Metric.infDist x (S i) := by
  rfl

omit [Finite ι] in
/-- For a finite nonempty family, the supremum of the distance functions is the finite maximum
over all indices. -/
lemma max_distance_to_sets_eq_sup'_univ (S : ι → Set α) [Fintype ι] (x : α) :
    max_distance_to_sets S x =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Metric.infDist x (S i)) := by
  classical
  rw [max_distance_to_sets_eq_iSup]
  symm
  exact Finset.sup'_univ_eq_ciSup (f := fun i ↦ Metric.infDist x (S i))

/-- The maximum distance to a finite nonempty family of sets satisfies a one-sided triangle
inequality. -/
lemma max_distance_to_sets_le_add_dist (S : ι → Set α) (x y : α) :
    max_distance_to_sets S x ≤ max_distance_to_sets S y + dist x y := by
  rw [max_distance_to_sets_eq_iSup, max_distance_to_sets_eq_iSup]
  refine ciSup_le fun i ↦ ?_
  calc
    Metric.infDist x (S i) ≤ Metric.infDist y (S i) + dist x y :=
      Metric.infDist_le_infDist_add_dist
    _ ≤ (⨆ j, Metric.infDist y (S j)) + dist x y :=
      add_le_add_left
        (le_ciSup (Set.finite_range (fun j ↦ Metric.infDist y (S j))).bddAbove i) _

/-- The maximum distance to a finite nonempty family of sets is globally Lipschitz with
constant one. -/
theorem lipschitzWith_max_distance_to_sets (S : ι → Set α) :
    LipschitzWith 1 (max_distance_to_sets S) := by
  exact
    LipschitzWith.of_le_add (f := max_distance_to_sets S)
      (fun x y ↦ max_distance_to_sets_le_add_dist (S := S) (x := x) (y := y))

end

end
