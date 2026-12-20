/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.MeasurableSpace.NCard
public import ReasLib.Data.Int.LatticePoint

/-!
# Open clusters on the integer lattice

Given pairwise connectivity events, the open cluster of a site is the random
set of lattice points connected to it. Measurability of the connectivity
events gives measurability of this set-valued map and of its extended
cardinality, which can take the value infinity.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 2.
-/

@[expose] public section

open Set MeasureTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {d : ℕ}

/-- The open cluster of a site `x` for a percolation connectivity event family `connectionEvent`,
viewed as the random set of lattice points connected to `x`. -/
def openCluster
    (connectionEvent : LatticePoint d → LatticePoint d → Set Ω)
    (x : LatticePoint d) : Ω → Set (LatticePoint d) :=
  fun ω ↦ {y | ω ∈ connectionEvent x y}

/-- The size of the open cluster at `x`, represented as the extended cardinality of the random set
of sites connected to `x`. -/
noncomputable def openClusterSize
    (connectionEvent : LatticePoint d → LatticePoint d → Set Ω)
    (x : LatticePoint d) : Ω → ℕ∞ :=
  fun ω ↦ (openCluster connectionEvent x ω).encard

/-- The open-cluster size is the extended cardinality of the open cluster. -/
theorem openClusterSize_def {Ω : Type u} {d : ℕ}
    (connectionEvent : LatticePoint d → LatticePoint d → Set Ω)
    (x : LatticePoint d) :
    openClusterSize connectionEvent x = fun ω ↦ (openCluster connectionEvent x ω).encard := rfl

/-- Membership in the random open cluster is exactly the underlying
connectivity event. -/
lemma openCluster_mem_iff
    {Ω : Type u} {d : ℕ}
    (connectionEvent : LatticePoint d → LatticePoint d → Set Ω)
    (x y : LatticePoint d) (ω : Ω) :
    y ∈ openCluster connectionEvent x ω ↔ ω ∈ connectionEvent x y := by
  -- Unfolding `openCluster` turns set membership into the original connectivity event.
  rfl

/-- If every connectivity event is measurable, then the random open cluster
is measurable as a `Set`-valued map. -/
lemma measurable_openCluster
    (connectionEvent : LatticePoint d → LatticePoint d → Set Ω)
    (hmeas : ∀ x y : LatticePoint d, MeasurableSet (connectionEvent x y))
    (x : LatticePoint d) :
    Measurable (openCluster connectionEvent x) := by
  -- A `Set`-valued map is measurable once each coordinate membership predicate is measurable.
  refine measurable_set_iff.2 ?_
  intro y
  -- Rewrite the membership event back to the given measurable connectivity event.
  have hmem : MeasurableSet {ω | y ∈ openCluster connectionEvent x ω} := by
    simpa [openCluster_mem_iff] using hmeas x y
  exact measurableSet_setOfPred.1 hmem

-- Proof sketch: view `openClusterSize connectionEvent x` as the composition of the random set
-- `ω ↦ {y | ω ∈ connectionEvent x y}` with `Set.encard`, and use countability of `ℤ^d` together
-- with the coordinatewise measurability of the connectivity events.
/-- If every connectivity event is measurable, then the extended cardinality of the open
cluster at `x` is a measurable `ℕ∞`-valued function. -/
theorem measurable_openClusterSize
    (connectionEvent : LatticePoint d → LatticePoint d → Set Ω)
    (hmeas : ∀ x y : LatticePoint d, MeasurableSet (connectionEvent x y))
    (x : LatticePoint d) :
    Measurable (openClusterSize connectionEvent x) := by
  -- The cluster size is `Set.encard` applied to the measurable random set `openCluster`.
  simpa only [openClusterSize_def, Function.comp_def] using
    measurable_encard.comp (measurable_openCluster connectionEvent hmeas x)
