/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Min Cui, Qiming Dai, Shu Miao, Wanli Ma, Yi Yuan, Zichen Wang, Ziyu Wang, Zaiwen Wen, Yifan Bai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Basic
public import Mathlib.Data.Set.Image
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Neighborhoods and the basic open-set topology vocabulary

Open neighborhoods in a topological space and the point predicates, closure,
relative topology, and continuity notions derived from them.
-/

universe u

open Filter Topology

@[expose] public section Neighborhood

/-- A bundled topological space: a type together with a topology on it. -/
public abbrev TopologicalSpacePair : Type (u + 1) :=
  Σ X : Type u, TopologicalSpace X

/-- A set is a neighborhood of a point if it is open and contains the point. -/
public def IsNeighborhood {X : Type u} [TopologicalSpace X] (x : X) (U : Set X) : Prop :=
  IsOpen U ∧ x ∈ U

/-- A sequence indexed by the integers converges to a point from index `m` if it eventually lies
in every neighborhood of the point. -/
public def TopologicalConvergesFrom {X : Type u} [TopologicalSpace X] (m : ℤ) (xseq : ℤ → X)
    (x : X) :
    Prop :=
  ∀ V : Set X, IsNeighborhood x V → ∃ N ≥ m, ∀ n ≥ N, xseq n ∈ V

/-- A point is an interior point of a set if some neighborhood of it is contained in the set. -/
public def IsInteriorPointTopological {X : Type u} [TopologicalSpace X] (E : Set X) (x0 : X) :
    Prop :=
  ∃ V : Set X, IsNeighborhood x0 V ∧ V ⊆ E

/-- A point is an exterior point of a set if some neighborhood of the point is disjoint from the
set. -/
public def IsExteriorPointTopological {X : Type u} [TopologicalSpace X] (E : Set X) (x0 : X) :
    Prop :=
  ∃ V : Set X, IsNeighborhood x0 V ∧ V ∩ E = ∅

/-- A point is a boundary point of a set if it is neither an interior nor an exterior point. -/
public def IsBoundaryPointTopological {X : Type u} [TopologicalSpace X] (E : Set X) (x0 : X) :
    Prop :=
  ¬ IsInteriorPointTopological E x0 ∧ ¬ IsExteriorPointTopological E x0

/-- A point is adherent to a set if every neighborhood that contains an open neighborhood of the
point meets the set. -/
public def IsAdherentPointTopological {X : Type u} [TopologicalSpace X] (E : Set X) (x0 : X) :
    Prop :=
  ∀ V : Set X, (∃ U : Set X, IsNeighborhood x0 U ∧ U ⊆ V) → (V ∩ E).Nonempty

/-- The topological closure of a set, defined as the set of its adherent points. -/
public def closureSetTopological {X : Type u} [TopologicalSpace X] (E : Set X) : Set X :=
  {x | IsAdherentPointTopological E x}

/-- The relative (subspace) topology on a subset, given by the intersections of open sets with the
subset. -/
public def relativeTopology {X : Type u} [TopologicalSpace X] (Y : Set X) : Set (Set X) :=
  {U : Set X | ∃ V : Set X, IsOpen V ∧ U = V ∩ Y}

/-- A set is relatively open in a subset if it is contained in that subset and its preimage
under the subtype inclusion is open. -/
public def IsRelOpen {X : Type u} [TopologicalSpace X] (Y E : Set X) : Prop :=
  And (Set.Subset E Y)
    (IsOpen (Set.preimage (Subtype.val : {x // Y x} → X) E))

/-- A set is relatively closed in a subset if it is contained in that subset and its preimage
under the subtype inclusion is closed. -/
public def IsRelClosed {X : Type u} [TopologicalSpace X] (Y E : Set X) : Prop :=
  And (Set.Subset E Y)
    (IsClosed (Set.preimage (Subtype.val : {x // Y x} → X) E))

/-- A set is relatively open in a subset if and only if it is the intersection of an ambient
open set with that subset. -/
public theorem isRelOpen_iff_eq_inter {X : Type u} [TopologicalSpace X] {Y E : Set X} :
    IsRelOpen Y E ↔ ∃ V : Set X, IsOpen V ∧ E = Set.inter V Y := by
  constructor
  · intro hRelOpen
    rcases hRelOpen with ⟨hEY, hOpen⟩
    rcases isOpen_induced_iff.mp hOpen with ⟨V, hVopen, hpre⟩
    refine ⟨V, hVopen, ?_⟩
    have hinter := Subtype.preimage_coe_eq_preimage_coe_iff.mp hpre
    calc
      E = Y ∩ E := (Set.inter_eq_right.mpr hEY).symm
      _ = Y ∩ V := hinter.symm
      _ = Set.inter V Y := Set.inter_comm Y V
  · intro hExists
    rcases hExists with ⟨V, hVopen, hE⟩
    have hEY : E ⊆ Y := by
      intro x hx
      have hx' : x ∈ Set.inter V Y := by
        simpa [hE] using hx
      exact hx'.2
    have hOpenPreV :
        IsOpen (Set.preimage (Subtype.val : {x // Y x} → X) V) :=
      hVopen.preimage continuous_subtype_val
    have hPre :
        Set.preimage (Subtype.val : {x // Y x} → X) E =
          Set.preimage (Subtype.val : {x // Y x} → X) V := by
      calc
        Set.preimage (Subtype.val : {x // Y x} → X) E =
            Set.preimage (Subtype.val : {x // Y x} → X) (Set.inter V Y) := by
          simp [hE]
        _ = Set.preimage (Subtype.val : {x // Y x} → X) V := by
          exact Subtype.preimage_coe_inter_self (s := Y) (t := V)
    have hOpenPreE :
        IsOpen (Set.preimage (Subtype.val : {x // Y x} → X) E) := by
      simpa [hPre] using hOpenPreV
    exact And.intro hEY hOpenPreE

/-- A set is relatively closed in a subset if and only if it is the intersection of an ambient
closed set with that subset. -/
public theorem isRelClosed_iff_eq_inter {X : Type u} [TopologicalSpace X] {Y E : Set X} :
    IsRelClosed Y E ↔ ∃ K : Set X, IsClosed K ∧ E = Set.inter K Y := by
  constructor
  · intro hRelClosed
    rcases hRelClosed with ⟨hEY, hClosed⟩
    rcases isClosed_induced_iff.mp hClosed with ⟨K, hKclosed, hpre⟩
    refine ⟨K, hKclosed, ?_⟩
    have hinter := Subtype.preimage_coe_eq_preimage_coe_iff.mp hpre
    calc
      E = Y ∩ E := (Set.inter_eq_right.mpr hEY).symm
      _ = Y ∩ K := hinter.symm
      _ = Set.inter K Y := Set.inter_comm Y K
  · intro hExists
    rcases hExists with ⟨K, hKclosed, hE⟩
    have hEY : E ⊆ Y := by
      intro x hx
      have hx' : x ∈ Set.inter K Y := by
        simpa [hE] using hx
      exact hx'.2
    have hClosedPreK :
        IsClosed (Set.preimage (Subtype.val : {x // Y x} → X) K) :=
      hKclosed.preimage continuous_subtype_val
    have hPre :
        Set.preimage (Subtype.val : {x // Y x} → X) E =
          Set.preimage (Subtype.val : {x // Y x} → X) K := by
      calc
        Set.preimage (Subtype.val : {x // Y x} → X) E =
            Set.preimage (Subtype.val : {x // Y x} → X) (Set.inter K Y) := by
          simp [hE]
        _ = Set.preimage (Subtype.val : {x // Y x} → X) K := by
          exact Subtype.preimage_coe_inter_self (s := Y) (t := K)
    have hClosedPreE :
        IsClosed (Set.preimage (Subtype.val : {x // Y x} → X) E) := by
      simpa [hPre] using hClosedPreK
    exact And.intro hEY hClosedPreE

/-- A function is continuous at a point if and only if every open set containing its value
contains the image of some open set containing the point. -/
public theorem continuousAt_iff_exists_open_image_subset
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (x0 : X) :
    ContinuousAt f x0 ↔
      ∀ V : Set Y, IsOpen V → f x0 ∈ V →
        ∃ U : Set X, IsOpen U ∧ x0 ∈ U ∧ f '' U ⊆ V := by
  constructor
  · intro hcont V hVopen hx0V
    have hVnhds : V ∈ nhds (f x0) := IsOpen.mem_nhds hVopen hx0V
    have hpre : f ⁻¹' V ∈ nhds x0 :=
      (continuousAt_def (f:=f) (x:=x0)).1 hcont V hVnhds
    rcases (mem_nhds_iff).1 hpre with ⟨U, hUsub, hUopen, hx0U⟩
    refine ⟨U, hUopen, hx0U, ?_⟩
    exact (Set.image_subset_iff).2 hUsub
  · intro hopen
    refine (continuousAt_def (f:=f) (x:=x0)).2 ?_
    intro A hA
    rcases (mem_nhds_iff).1 hA with ⟨V, hVsub, hVopen, hx0V⟩
    rcases hopen V hVopen hx0V with ⟨U, hUopen, hx0U, himage⟩
    have hUsubV : U ⊆ f ⁻¹' V := (Set.image_subset_iff).1 himage
    have hUsubA : U ⊆ f ⁻¹' A := by
      intro x hx
      exact hVsub (hUsubV hx)
    exact (mem_nhds_iff).2 ⟨U, hUsubA, hUopen, hx0U⟩

/-- A function is continuous at a point if every neighborhood of its value at the point contains
the image of a neighborhood of the point. -/
public def IsContinuousAtTopological {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (x0 : X) : Prop :=
  ∀ V : Set Y, IsNeighborhood (f x0) V → ∃ U : Set X, IsNeighborhood x0 U ∧ f '' U ⊆ V

/-- A function is continuous if it is continuous at every point. -/
public def IsContinuousTopological {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  ∀ x : X, IsContinuousAtTopological f x


/-- Every open ball of positive radius is an open neighborhood of its center. -/
public theorem metric_ball_isNeighborhood {X : Type u} [MetricSpace X] (x : X) {r : ℝ}
    (hr : 0 < r) :
    IsNeighborhood x (Metric.ball x r) := by
  unfold IsNeighborhood
  constructor
  · simpa using (Metric.isOpen_ball : IsOpen (Metric.ball x r))
  · simpa using (Metric.mem_ball_self (x := x) hr)

/-- Every type admits a topology whose open sets are exactly the empty set and the whole space. -/
public theorem exists_topology_only_empty_univ (X : Type u) :
    ∃ T : TopologicalSpace X, ∀ U : Set X, @IsOpen X T U ↔ U = ∅ ∨ U = Set.univ := by
  refine ⟨⊤, ?_⟩
  intro U
  simpa using (TopologicalSpace.isOpen_top_iff (U := U))

/-- A set belongs to the neighborhood filter of `x` exactly when it contains an open set
containing `x`. -/
public theorem mem_nhds_iff_exists_open_subset {X : Type u} [TopologicalSpace X] {x : X} {V : Set X} :
    V ∈ nhds x ↔ ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ V := by
  simpa [and_assoc, and_left_comm, and_comm] using
    (mem_nhds_iff : V ∈ nhds x ↔ ∃ U ⊆ V, IsOpen U ∧ x ∈ U)

/-- A point lies in the interior of a set exactly when the set contains a neighborhood of that point. -/
public theorem mem_interior_iff_exists_mem_nhds_subset {X : Type u} [TopologicalSpace X] {x : X}
    {C : Set X} : x ∈ interior C ↔ ∃ V : Set X, V ∈ 𝓝 x ∧ V ⊆ C := by
  rw [mem_interior_iff_mem_nhds]
  constructor
  · intro hC
    exact ⟨C, hC, fun _ hx ↦ hx⟩
  · rintro ⟨V, hV, hVC⟩
    exact Filter.mem_of_superset hV hVC

end Neighborhood

/-- A point lies in the interior of a set in a pseudometric space if and only if some
positive-radius open ball centered at the point is contained in the set. -/
public theorem Metric.mem_interior_iff_exists_ball_subset {X : Type u} [PseudoMetricSpace X]
    {s : Set X} {x : X} :
    x ∈ interior s ↔ ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ s :=
  mem_interior_iff_mem_nhds.trans Metric.mem_nhds_iff

/-- An interior point of a set in a pseudometric space is the center of a positive-radius open
ball contained in the set. -/
public theorem Metric.exists_ball_subset_of_mem_interior {X : Type u} [PseudoMetricSpace X]
    {s : Set X} {x : X} (hx : x ∈ interior s) : ∃ r > 0, Metric.ball x r ⊆ s :=
  Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
