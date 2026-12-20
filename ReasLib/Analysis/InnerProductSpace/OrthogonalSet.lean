/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
import ReasLib.Analysis.InnerProductSpace.Orthogonal

/-!
# Orthogonality to a set

`Set.orthogonalSet S` consists of the vectors orthogonal to every point
of `S`. It agrees with the orthogonal complement of the closed linear span
of `S` and specializes to the usual orthogonal complement for a submodule.

In a real Hilbert space, the sum of `S` and its orthogonal set consists
precisely of the points whose orthogonal projection onto the closed span
belongs to `S`.

## References

* Heinz H. Bauschke and Patrick L. Combettes,
  *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 6.
-/

@[expose] public section

open scoped InnerProductSpace Pointwise

universe u

namespace Set

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The orthogonal set of a subset of a real inner product space consists of the vectors
orthogonal to every point of the subset. -/
def orthogonalSet (C : Set E) : Set E :=
  {u | ∀ x ∈ C, ⟪x, u⟫_ℝ = 0}

scoped notation:max C "^⊥" => Set.orthogonalSet C

-- Proof sketch: unfold `orthogonalSet` and simplify the defining predicate.
/-- Membership in the orthogonal set means being orthogonal to every point of the original set. -/
theorem mem_orthogonalSet {C : Set E} {u : E} :
    u ∈ orthogonalSet C ↔ ∀ x ∈ C, ⟪x, u⟫_ℝ = 0 := by
  -- Unfold the defining set to expose the pointwise orthogonality condition.
  simp [orthogonalSet]

/-- The orthogonal set of a real submodule is the carrier of its orthogonal complement. -/
theorem orthogonalSet_eq_submodule_orthogonal (C : Submodule ℝ E) :
    orthogonalSet (C : Set E) = (Cᗮ : Set E) := by
  ext u
  exact mem_orthogonalSet.trans (C.mem_orthogonal u).symm

/-- Orthogonality to a set is equivalent to orthogonality to its closed linear span. -/
theorem orthogonalSet_eq_closedSpan_orthogonal (S : Set E) :
    S^⊥ = (((Submodule.span ℝ S).topologicalClosure)ᗮ : Set E) := by
  rw [Submodule.orthogonal_closure]
  ext u
  exact mem_orthogonalSet.trans Submodule.mem_orthogonal_span_iff.symm

/-- The sum of a set with its orthogonal set is the preimage of the set under the
orthogonal projection onto its closed linear span. -/
theorem add_orthogonalSet_eq_preimage_starProjection [CompleteSpace E] (S : Set E) :
    let V : Submodule ℝ E := (Submodule.span ℝ S).topologicalClosure
    S + S^⊥ = V.starProjection ⁻¹' S := by
  let V : Submodule ℝ E := (Submodule.span ℝ S).topologicalClosure
  change S + S^⊥ = V.starProjection ⁻¹' S
  ext x
  change x ∈ S + S^⊥ ↔ V.starProjection x ∈ S
  rw [orthogonalSet_eq_closedSpan_orthogonal S]
  change x ∈ S + (Vᗮ : Set E) ↔ V.starProjection x ∈ S
  constructor
  · intro hx
    obtain ⟨s, hs, u, hu, rfl⟩ := Set.mem_add.mp hx
    have hsV : s ∈ V :=
      (Submodule.span ℝ S).le_topologicalClosure (Submodule.subset_span hs)
    have hs_proj : V.starProjection s = s := Submodule.starProjection_eq_self_iff.mpr hsV
    have hu_proj : V.starProjection u = 0 :=
      V.eq_starProjection_of_mem_orthogonal V.zero_mem
        (by simpa only [sub_zero, SetLike.mem_coe] using hu)
    simpa only [map_add, hs_proj, hu_proj, add_zero] using hs
  · intro hx
    exact Set.mem_add.mpr
      ⟨V.starProjection x, hx, x - V.starProjection x, V.sub_starProjection_mem_orthogonal x,
        by rw [add_comm, sub_add_cancel]⟩

end Set
