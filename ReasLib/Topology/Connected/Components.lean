/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Connected.Metric

/-!
# Connected components of metric spaces

Two points of a metric space are equivalent when they lie in a common connected
subset. The equivalence class of a point is its connected component. Each class
is connected in the induced metric and closed in the ambient space.

## References

* Terence Tao, *Analysis II*, Chapter 2, Section 2.4.
-/

@[expose] public section

/-- Two points of a metric space are related when a connected subset contains both points. -/
def Metric.ConnectedInSubset (X : Type*) [MetricSpace X] (x y : X) : Prop :=
  ∃ C : Set X, Metric.IsConnectedSubset X C ∧ x ∈ C ∧ y ∈ C

/-- The class of a point consists of all points sharing a connected subset with it. -/
def Metric.connectedInSubsetClass (X : Type*) [MetricSpace X] (x : X) : Set X :=
  {y : X | Metric.ConnectedInSubset X x y}

/-- Two points share a connected subset if and only if the second belongs to the connected component of the first. -/
lemma Metric.connectedInSubset_iff_mem_connectedComponent
    {X : Type*} [MetricSpace X] {x y : X} :
    Metric.ConnectedInSubset X x y ↔ y ∈ connectedComponent x := by
  simpa only [Metric.ConnectedInSubset, Metric.isConnectedSubset_iff_isConnected] using
    (mem_connectedComponent_iff_exists_isConnected (x := x) (y := y)).symm

/-- The class of points sharing a connected subset with a given point equals its connected component. -/
lemma Metric.connectedInSubsetClass_eq_connectedComponent
    {X : Type*} [MetricSpace X] (x : X) :
    Metric.connectedInSubsetClass X x = connectedComponent x := by
  ext y
  constructor
  · intro hy
    change Metric.ConnectedInSubset X x y at hy
    exact
      (Metric.connectedInSubset_iff_mem_connectedComponent
            (X := X) (x := x) (y := y)).1 hy
  · intro hy
    change Metric.ConnectedInSubset X x y
    exact
      (Metric.connectedInSubset_iff_mem_connectedComponent
            (X := X) (x := x) (y := y)).2 hy

/-- Sharing a connected subset defines an equivalence relation on a metric space. -/
lemma Metric.equivalence_connectedInSubset
    {X : Type*} [MetricSpace X] :
    Equivalence (Metric.ConnectedInSubset X) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have hx : x ∈ connectedComponent x := mem_connectedComponent
    exact
      (Metric.connectedInSubset_iff_mem_connectedComponent
            (X := X) (x := x) (y := x)).2 hx
  · intro x y hxy
    have hy : y ∈ connectedComponent x :=
      (Metric.connectedInSubset_iff_mem_connectedComponent
            (X := X) (x := x) (y := y)).1 hxy
    have hEq : connectedComponent x = connectedComponent y :=
      connectedComponent_eq hy
    apply
      (Metric.connectedInSubset_iff_mem_connectedComponent
            (X := X) (x := y) (y := x)).2
    simpa [hEq] using (mem_connectedComponent (x := x))
  · intro x y z hxy hyz
    have hy : y ∈ connectedComponent x :=
      (Metric.connectedInSubset_iff_mem_connectedComponent
            (X := X) (x := x) (y := y)).1 hxy
    have hz : z ∈ connectedComponent y :=
      (Metric.connectedInSubset_iff_mem_connectedComponent
            (X := X) (x := y) (y := z)).1 hyz
    have hEq : connectedComponent x = connectedComponent y :=
      connectedComponent_eq hy
    apply
      (Metric.connectedInSubset_iff_mem_connectedComponent
            (X := X) (x := x) (y := z)).2
    simpa [hEq] using hz

/-- Sharing a connected subset is an equivalence relation on a metric space, and every class is connected in its induced metric and closed in the ambient space. -/
theorem Metric.connectedInSubset_equivalence_and_class_connected_closed (X : Type*) [MetricSpace X] :
    Equivalence (Metric.ConnectedInSubset X) ∧
      ∀ x : X, Metric.IsConnectedSubset X (Metric.connectedInSubsetClass X x) ∧
        IsClosed (Metric.connectedInSubsetClass X x) := by
  refine ⟨?_, ?_⟩
  · exact Metric.equivalence_connectedInSubset (X := X)
  · intro x
    have hclass : Metric.connectedInSubsetClass X x = connectedComponent x :=
      Metric.connectedInSubsetClass_eq_connectedComponent (X := X) x
    have hconn : IsConnected (connectedComponent x) := isConnected_connectedComponent
    have hconnSub : Metric.IsConnectedSubset X (connectedComponent x) :=
      (Metric.isConnectedSubset_iff_isConnected X (connectedComponent x)).2 hconn
    have hclosed : IsClosed (connectedComponent x) := isClosed_connectedComponent
    refine ⟨?_, ?_⟩
    · simpa [hclass] using hconnSub
    · simpa [hclass] using hclosed

end
