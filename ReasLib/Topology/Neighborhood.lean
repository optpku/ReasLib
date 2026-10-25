/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Topology.Basic
public import Mathlib.Data.Set.Image
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order

/-!
# Neighborhoods and the basic open-set topology vocabulary

Open neighborhoods in a topological space and the point predicates, closure,
relative topology, and continuity notions derived from them.
-/

universe u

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

/-- A function is continuous at a point if every neighborhood of its value at the point contains
the image of a neighborhood of the point. -/
public def IsContinuousAtTopological {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (x0 : X) : Prop :=
  ∀ V : Set Y, IsNeighborhood (f x0) V → ∃ U : Set X, IsNeighborhood x0 U ∧ f '' U ⊆ V

/-- A function is continuous if it is continuous at every point. -/
public def IsContinuousTopological {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) : Prop :=
  ∀ x : X, IsContinuousAtTopological f x

end Neighborhood
