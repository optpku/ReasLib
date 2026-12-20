/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.MetricSpace.Discrete
public import ReasLib.Topology.Connected
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Connectedness in metric spaces

The module defines disconnectedness by a separation into two disjoint nonempty open
sets. Connectedness requires nonemptiness and the absence of such a separation.
For subsets with the induced metric, this definition agrees with `IsConnected`.

Continuous images of connected sets are connected, so real-valued continuous maps
on connected sets take every intermediate value. Every subset with at least two
points in a space with the zero-or-one discrete metric is disconnected. A map
from a connected metric space to such a discrete space is continuous exactly when
it is constant. Nonempty path-connected sets and closures of connected sets are
also connected.

## References

* Terence Tao, *Analysis II*, Chapter 2, Section 2.4.
-/

@[expose] public section

/-- A metric space is disconnected if it admits disjoint nonempty open subsets whose union is the whole space. -/
def Metric.IsDisconnectedSpace (X : Type*) [MetricSpace X] : Prop :=
  ∃ V W : Set X, IsOpen V ∧ IsOpen W ∧ V.Nonempty ∧ W.Nonempty ∧ Disjoint V W ∧
    V ∪ W = Set.univ

/-- A metric space is connected if it is nonempty and admits no separation into disjoint nonempty open sets. The empty space is neither connected nor disconnected. -/
def Metric.IsConnectedSpace (X : Type*) [MetricSpace X] : Prop :=
  Nonempty X ∧ ¬ Metric.IsDisconnectedSpace X

/-- A subset is connected when its subtype with the induced metric is connected. -/
def Metric.IsConnectedSubset (X : Type*) [MetricSpace X] (Y : Set X) : Prop :=
  Metric.IsConnectedSpace ↥Y

/-- A subset is disconnected when its subtype with the induced metric is disconnected. -/
def Metric.IsDisconnectedSubset (X : Type*) [MetricSpace X] (Y : Set X) : Prop :=
  Metric.IsDisconnectedSpace ↥Y

/-- Connectedness defined by nonemptiness and absence of an open separation is equivalent to connectedness of the universal set. -/
lemma Metric.isConnectedSpace_iff_isConnected_univ
    (Y : Type*) [MetricSpace Y] :
    Metric.IsConnectedSpace Y ↔ IsConnected (Set.univ : Set Y) := by
  classical
  constructor
  · intro hconn
    have hpre : IsPreconnected (Set.univ : Set Y) := by
      by_contra hnot
      have hdis : Metric.IsDisconnectedSpace Y :=
        (exists_open_separation_iff_not_isPreconnected_univ Y).2 hnot
      exact hconn.2 hdis
    constructor
    · rcases hconn.1 with ⟨x⟩
      refine ⟨x, ?_⟩
      simp
    · exact hpre
  · intro hconn
    constructor
    · rcases hconn.1 with ⟨x, hx⟩
      exact ⟨x⟩
    · intro hdis
      have hnot : ¬ IsPreconnected (Set.univ : Set Y) :=
        (exists_open_separation_iff_not_isPreconnected_univ Y).1 hdis
      exact hnot hconn.2

/-- Connectedness of a subset through its induced metric is equivalent to topological connectedness of that subset. -/
lemma Metric.isConnectedSubset_iff_isConnected (X : Type*) [MetricSpace X]
    (E : Set X) : Metric.IsConnectedSubset X E ↔ IsConnected E := by
  constructor
  · intro hconn
    have hconn' : IsConnected (Set.univ : Set ↥E) :=
      (Metric.isConnectedSpace_iff_isConnected_univ (Y := ↥E)).1 hconn
    have hcs : ConnectedSpace E :=
      (connectedSpace_iff_univ (α := E)).2 hconn'
    exact (isConnected_iff_connectedSpace (s := E)).2 hcs
  · intro hconn
    have hcs : ConnectedSpace E :=
      (isConnected_iff_connectedSpace (s := E)).1 hconn
    have hconn' : IsConnected (Set.univ : Set ↥E) :=
      (connectedSpace_iff_univ (α := E)).1 hcs
    exact
      (Metric.isConnectedSpace_iff_isConnected_univ (Y := ↥E)).2 hconn'

/-- The image of a connected subset under a continuous map between metric spaces is connected. -/
theorem Metric.isConnectedSubset_image {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} (hf : Continuous f) {E : Set X} (hE : Metric.IsConnectedSubset X E) :
    Metric.IsConnectedSubset Y (f '' E) := by
  have hconn : IsConnected E :=
    (Metric.isConnectedSubset_iff_isConnected X E).1 hE
  have himage : IsConnected (f '' E) :=
    hconn.image f hf.continuousOn
  exact (Metric.isConnectedSubset_iff_isConnected Y (f '' E)).2 himage

/-- A continuous real-valued map on a connected subset of a metric space takes every value between the images of any two members, in either endpoint order. -/
theorem Metric.intermediate_value_isConnectedSubset {X : Type*} [MetricSpace X] {f : X → ℝ}
    (hf : Continuous f) {E : Set X} (hE : Metric.IsConnectedSubset X E) {a b : X} (ha : a ∈ E)
    (hb : b ∈ E) {y : ℝ} (hy : f a ≤ y ∧ y ≤ f b ∨ f b ≤ y ∧ y ≤ f a) :
    ∃ c ∈ E, f c = y := by
  have hconn : IsConnected E :=
    (Metric.isConnectedSubset_iff_isConnected X E).1 hE
  have himage : IsConnected (f '' E) :=
    hconn.image f hf.continuousOn
  have hOrd : Set.OrdConnected (f '' E) :=
    (isPreconnected_iff_ordConnected (s := f '' E)).1 himage.2
  have hfa : f a ∈ f '' E := ⟨a, ha, rfl⟩
  have hfb : f b ∈ f '' E := ⟨b, hb, rfl⟩
  cases hy with
  | inl hy1 =>
      have hyIcc : y ∈ Set.Icc (f a) (f b) := hy1
      have hyImage : y ∈ f '' E := (hOrd.out hfa hfb) hyIcc
      rcases hyImage with ⟨c, hcE, hfc⟩
      exact ⟨c, hcE, hfc⟩
  | inr hy2 =>
      have hyIcc : y ∈ Set.Icc (f b) (f a) := hy2
      have hyImage : y ∈ f '' E := (hOrd.out hfb hfa) hyIcc
      rcases hyImage with ⟨c, hcE, hfc⟩
      exact ⟨c, hcE, hfc⟩

/-- A subset containing two distinct points of a metric space with the zero-or-one discrete distance is disconnected in its induced metric. -/
theorem Metric.isDisconnectedSubset_of_two_points_of_discreteMetric {X : Type*} [MetricSpace X]
    (hdisc : ∀ x y : X, dist x y = discreteMetric (X := X) x y) {E : Set X}
    (hE : ∃ x ∈ E, ∃ y ∈ E, x ≠ y) :
    Metric.IsDisconnectedSubset X E := by
  classical
  rcases hE with ⟨x, hxE, y, hyE, hxy⟩
  let a : ↥E := ⟨x, hxE⟩
  let b : ↥E := ⟨y, hyE⟩
  let V : Set ↥E := {a}
  let W : Set ↥E := Vᶜ
  refine ⟨V, W, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hVopen : IsOpen ({a} : Set ↥E) :=
      isOpen_singleton_subtype_of_discreteMetric (hdisc := hdisc) (E := E) a
    simpa [V] using hVopen
  · have hVclosed : IsClosed V := by
      simpa [V] using (isClosed_singleton : IsClosed ({a} : Set ↥E))
    simpa [W] using (isOpen_compl_iff).2 hVclosed
  · refine ⟨a, ?_⟩
    simp [V]
  · have hba : b ≠ a := by
      intro h
      have hval : (b : X) = (a : X) := congrArg Subtype.val h
      have hval' : y = x := by
        simpa [a, b] using hval
      exact hxy hval'.symm
    refine ⟨b, ?_⟩
    simp [W, V, hba]
  · refine (Set.disjoint_left).2 ?_
    intro z hzV hzW
    have hzW' : z ∉ V := by
      simpa [W] using hzW
    exact hzW' hzV
  · simpa [W] using (Set.union_compl_self V)

/-- A map from a nonempty connected metric space to a metric space with the zero-or-one discrete distance is continuous if and only if all its values are equal. -/
theorem Metric.continuous_iff_constant_of_connected_discrete {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (hX : Metric.IsConnectedSpace X)
    (hdisc : ∀ y1 y2 : Y, dist y1 y2 = discreteMetric (X := Y) y1 y2) (f : X → Y) :
    Continuous f ↔ ∀ x1 x2 : X, f x1 = f x2 := by
  classical
  constructor
  · intro hf x1 x2
    have hconnX : IsConnected (Set.univ : Set X) :=
      (Metric.isConnectedSpace_iff_isConnected_univ (Y := X)).1 hX
    have hconnImage : IsConnected (f '' (Set.univ : Set X)) :=
      hconnX.image f hf.continuousOn
    have hconnSub : Metric.IsConnectedSubset Y (f '' (Set.univ : Set X)) :=
      (Metric.isConnectedSubset_iff_isConnected Y (f '' (Set.univ : Set X))).2
        hconnImage
    by_contra hne
    have hE :
        ∃ y1 ∈ f '' (Set.univ : Set X), ∃ y2 ∈ f '' (Set.univ : Set X), y1 ≠ y2 := by
      refine ⟨f x1, ?_, f x2, ?_, ?_⟩
      · refine ⟨x1, ?_, rfl⟩
        simp
      · refine ⟨x2, ?_, rfl⟩
        simp
      · exact hne
    have hdis : Metric.IsDisconnectedSubset Y (f '' (Set.univ : Set X)) :=
      Metric.isDisconnectedSubset_of_two_points_of_discreteMetric (X := Y) (hdisc := hdisc)
        (E := f '' (Set.univ : Set X)) hE
    exact hconnSub.2 hdis
  · intro hconst
    rcases hX.1 with ⟨x0⟩
    have hfun : f = fun _ : X => f x0 := by
      funext x
      exact hconst x x0
    rw [hfun]
    exact (continuous_const : Continuous (fun _ : X => f x0))

/-- Every nonempty path-connected subset of a metric space is connected in its induced metric. -/
theorem Metric.isConnectedSubset_of_nonempty_pathConnected {X : Type*} [MetricSpace X] {E : Set X}
    (hE_nonempty : E.Nonempty) (hE_path : IsPathConnected E) :
    Metric.IsConnectedSubset X E := by
  have hpath : IsPathConnected E := by
    exact hE_path
  have hpre : IsPreconnected E :=
    (IsPathConnected.isConnected hpath).2
  have hconn : IsConnected E := by
    constructor
    · exact hE_nonempty
    · exact hpre
  exact (Metric.isConnectedSubset_iff_isConnected X E).2 hconn

/-- The closure of a nonempty path-connected subset of a metric space is connected in its induced metric. -/
theorem Metric.isConnectedSubset_closure_of_pathConnected {X : Type*} [MetricSpace X] {E : Set X}
    (hE_nonempty : E.Nonempty) (hE_path : IsPathConnected E) :
    Metric.IsConnectedSubset X (closure E) := by
  have hconnsubset : Metric.IsConnectedSubset X E :=
    Metric.isConnectedSubset_of_nonempty_pathConnected (X := X) (E := E) hE_nonempty hE_path
  have hconn : IsConnected E :=
    (Metric.isConnectedSubset_iff_isConnected X E).1 hconnsubset
  have hconnclosure : IsConnected (closure E) :=
    IsConnected.closure hconn
  exact
    (Metric.isConnectedSubset_iff_isConnected X (closure E)).2 hconnclosure

/-- The closure of a connected subset of a metric space is connected in its induced metric. -/
theorem Metric.isConnectedSubset_closure {X : Type*} [MetricSpace X] {E : Set X}
    (hE : Metric.IsConnectedSubset X E) : Metric.IsConnectedSubset X (closure E) := by
  have hconn : IsConnected E :=
    (Metric.isConnectedSubset_iff_isConnected X E).1 hE
  have hconnclosure : IsConnected (closure E) :=
    IsConnected.closure hconn
  exact
    (Metric.isConnectedSubset_iff_isConnected X (closure E)).2 hconnclosure

end
