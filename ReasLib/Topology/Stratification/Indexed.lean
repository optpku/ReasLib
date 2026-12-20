/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Order.Setoid.Partition
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Topology.Stratification.Partition

/-!
# Indexed locally closed stratifications

An indexed stratification permits empty indexed strata.  The canonical partition views discard
those redundant indices while retaining the original ordered family for closure arguments.
-/

@[expose] public section

universe u v

open Set TopologicalSpace

variable {X : Type u} [TopologicalSpace X]

/-- An ordered, locally closed, pairwise-disjoint cover whose closures are unions of lower
strata. -/
@[stacks 09Y1 "indexed locally closed stratifications"]
structure IsStratification {I : Type v} [PartialOrder I] (strata : I → Set X) : Prop where
  /-- Distinct strata are disjoint. -/
  disjoint : Pairwise fun i j ↦ Disjoint (strata i) (strata j)
  /-- The strata cover the ambient space. -/
  cover : (⋃ i, strata i) = univ
  /-- Each stratum is locally closed. -/
  locallyClosed : ∀ i, IsLocallyClosed (strata i)
  /-- The closure of a stratum is contained in the union of lower strata. -/
  closure_subset : ∀ j, closure (strata j) ⊆ ⋃ i ∈ Set.Iic j, strata i

namespace IsStratification

variable {I : Type v} [PartialOrder I] {strata : I → Set X}

/-- The indices of the nonempty strata. -/
abbrev NonemptyIndex (strata : I → Set X) :=
  { i : I // (strata i).Nonempty }

/-- The family obtained by discarding empty indexed strata. -/
abbrev nonemptyStrata (strata : I → Set X) : NonemptyIndex strata → Set X :=
  fun i ↦ strata i.1

end IsStratification

/-- A finite indexed locally closed stratification, with its indexing data available for direct
downstream use. -/
@[stacks 09Y3 "finite stratifications"]
structure FiniteStratification (X : Type u) [TopologicalSpace X] where
  /-- The finite ordered index type. -/
  index : Type v
  /-- Finiteness of the index type. -/
  instFinite : Finite index
  /-- The order controlling frontier relations. -/
  instPartialOrder : PartialOrder index
  /-- The indexed family of strata. -/
  strata : index → Set X
  /-- The stratification conditions on the family of strata. -/
  isStratification : @IsStratification X _ index instPartialOrder strata

namespace FiniteStratification

variable {X : Type u} [TopologicalSpace X]

/-- Construct a finite stratification from a finite ordered family satisfying the stratification
conditions. -/
def ofStrata {I : Type v} [Finite I] [PartialOrder I] (strata : I → Set X)
    (hstrata : IsStratification strata) : FiniteStratification X where
  index := I
  instFinite := inferInstance
  instPartialOrder := inferInstance
  strata := strata
  isStratification := hstrata

end FiniteStratification

