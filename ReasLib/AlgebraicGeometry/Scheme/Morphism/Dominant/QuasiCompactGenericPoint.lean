/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Dominant.GenericPoint
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Topology.Connected.Separation
public import Mathlib.Topology.Spectral.ConstructibleTopology
public import ReasLib.AlgebraicGeometry.Scheme.Topology.Valuation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Dominance of quasi-compact morphisms from generic points

For a quasi-compact scheme morphism, dominance is equivalent to containing the generic point of
every irreducible component of the target.
-/

@[expose] public section

open AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The componentwise canonical-generic-point criterion is equivalent to containment of the set
of all generic points of the target. -/
theorem forall_genericPointOfComponent_mem_range_iff_genericPoints_subset_range
    {X S : Scheme.{u}} (f : X ⟶ S) :
    (∀ Z : irreducibleComponents S, (genericPoints.ofComponent Z : S) ∈ Set.range f.base) ↔
      genericPoints S ⊆ Set.range f.base := by
  constructor
  · intro h s hs
    simpa using h (genericPoints.equiv ⟨s, hs⟩)
  · intro h Z
    exact h (genericPoints.ofComponent Z).2

end AlgebraicGeometry
