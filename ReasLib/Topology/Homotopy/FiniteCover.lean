/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ze Yuan, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.OpenCover.CompactImage
public import Mathlib.Topology.Homotopy.Path

/-!
# Finite subfamilies covering loops and homotopies

Suppose an open cover is closed under nonempty finite intersections. The image of any
based loop, or of any homotopy between loops at the same basepoint, lies in the union of
a nonempty finite subfamily that is itself closed under nonempty finite intersections.
Compactness of the unit interval and its square gives finite image covers, which can then
be enlarged to intersection-closed subfamilies.

## References

* J. P. May, *A Concise Course in Algebraic Topology* (1999), Chapter 2.
-/

@[expose] public section

universe u v

variable {ι : Type v} {X : Type u} [TopologicalSpace X]

namespace TopologicalSpace.IsOpenCover

/-- Every loop in a space with an open cover closed under nonempty finite intersections has its
image in the union of a nonempty finite intersection-closed subfamily. Compactness of the unit
interval gives a finite image cover, which can then be enlarged to an intersection-closed stage. -/
theorem exists_stage_covering_loop
    (O : ι → TopologicalSpace.Opens X)
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : ClosedUnderNonemptyFiniteIntersections O)
    {x : X} (γ : Path x x) :
    ∃ S : FiniteIntersectionStage O,
      Set.range γ ⊆ ⋃ i ∈ (S : Finset ι), (O i : Set X) := by
  exact exists_stage_covering_range O hO hinter γ.toContinuousMap

/-- Every homotopy between loops at the same basepoint in a space with an intersection-closed
open cover has its image in the union of a nonempty finite intersection-closed subfamily.
Compactness of the square gives a finite image cover, which can then be enlarged to a stage. -/
theorem exists_stage_covering_homotopy
    (O : ι → TopologicalSpace.Opens X)
    (hO : TopologicalSpace.IsOpenCover O)
    (hinter : ClosedUnderNonemptyFiniteIntersections O)
    {x : X} {γ₀ γ₁ : Path x x} (H : Path.Homotopy γ₀ γ₁) :
    ∃ S : FiniteIntersectionStage O,
      Set.range H ⊆ ⋃ i ∈ (S : Finset ι), (O i : Set X) := by
  exact exists_stage_covering_range O hO hinter H.toContinuousMap

end TopologicalSpace.IsOpenCover
