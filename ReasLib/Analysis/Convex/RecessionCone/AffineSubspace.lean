/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.RecessionCone.Basic
public import ReasLib.Analysis.Convex.RecessionCone.Set
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Recession cones of affine subspaces

The recession cone of a nonempty affine subspace is its direction submodule,
so nonempty parallel affine subspaces have the same recession cone. The module
also identifies the lineality submodule of a translated submodule and shows
that the lineality of a nonempty set lies in the direction of its affine span.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 8.
-/

public section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A direction vector of an affine subspace belongs to its recession cone. -/
lemma direction_subset_recessionCone_affineSubspace
    (M : AffineSubspace Real E)
    {y : E} (hy : y ∈ M.direction) :
    y ∈ Set.rayRecessionCone ℝ (M : Set E) := by
  rw [Set.mem_rayRecessionCone_iff]
  intro x hx t _ht
  have hty : t • y ∈ M.direction := M.direction.smul_mem t hy
  have hmem : t • y +ᵥ x ∈ M :=
    AffineSubspace.vadd_mem_of_mem_direction (s := M) hty hx
  simpa [vadd_eq_add, add_comm] using hmem

/-- Any vector in the recession cone of a nonempty affine subspace lies in its direction. -/
lemma recessionCone_subset_direction_affineSubspace
    (M : AffineSubspace Real E)
    (hM : (M : Set E).Nonempty)
    {y : E}
    (hy : y ∈ Set.rayRecessionCone ℝ (M : Set E)) :
    y ∈ M.direction := by
  rcases hM with ⟨x0, hx0⟩
  have hx0y : x0 + y ∈ M := by
    have h := Set.mem_rayRecessionCone_iff.mp hy hx0 1 zero_le_one
    simpa using h
  have hdir : (x0 + y) -ᵥ x0 ∈ M.direction :=
    AffineSubspace.vsub_mem_direction (s := M) hx0y hx0
  simpa [vsub_eq_sub] using hdir

/-- The recession cone of a nonempty affine subspace `M` is its parallel submodule `L`. -/
theorem recessionCone_affineSubspace_eq_direction
    (M : AffineSubspace Real E)
    (hM : (M : Set E).Nonempty)
    (L : Submodule Real E)
    (hL : L = M.direction) :
    Set.rayRecessionCone ℝ (M : Set E) =
      (L : Set E) := by
  subst hL
  ext y
  constructor
  · intro hy
    exact recessionCone_subset_direction_affineSubspace (M := M) hM hy
  · intro hy
    exact direction_subset_recessionCone_affineSubspace (M := M) hy

/-- Parallel nonempty affine subspaces have the same recession cone. -/
theorem recessionCone_affine_parallel_eq {M M' : AffineSubspace Real (E)}
    (hM : (M : Set E).Nonempty)
    (hM' : (M' : Set E).Nonempty)
    (hparallel : M'.direction = M.direction) :
    Set.rayRecessionCone ℝ (M' : Set E) =
      Set.rayRecessionCone ℝ (M : Set E) := by
  rw [recessionCone_affineSubspace_eq_direction M' hM' _ hparallel.symm,
    recessionCone_affineSubspace_eq_direction M hM _ rfl]

/-- The lineality submodule of the affine translate `AffineSubspace.mk' x0 L` is `L`. -/
lemma linealitySubmodule_affineSubspace_mk' (x0 : E) (L : Submodule ℝ E) :
    linealitySubmodule ℝ (AffineSubspace.mk' x0 L : Set E) = L := by
  ext r
  rw [mem_linealitySubmodule_iff, mem_linealitySpace_iff]
  constructor
  · intro hr
    have hx0 : x0 ∈ (AffineSubspace.mk' x0 L : Set E) := by
      simp [AffineSubspace.mem_mk', vsub_eq_sub]
    have hx0_add : x0 + (1 : ℝ) • r ∈ (AffineSubspace.mk' x0 L : Set E) := hr hx0 1
    simpa [AffineSubspace.mem_mk', vsub_eq_sub, add_comm x0] using hx0_add
  · intro hr x hx a
    have hx' : x - x0 ∈ L := by
      simpa [AffineSubspace.mem_mk', vsub_eq_sub] using hx
    change x + a • r - x0 ∈ L
    have hadd : x - x0 + a • r ∈ L := L.add_mem hx' (L.smul_mem a hr)
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hadd

/-- Every lineality direction of a nonempty set lies in the direction of its affine span. -/
lemma linealitySubmodule_le_direction_of_nonempty_set {S : Set E} (hS_nonempty : S.Nonempty) :
    linealitySubmodule ℝ S ≤ (affineSpan ℝ S).direction := by
  intro r hr
  obtain ⟨x0, hx0S⟩ := hS_nonempty
  rw [mem_linealitySubmodule_iff, mem_linealitySpace_iff] at hr
  have hx0_add : x0 + r ∈ S := by simpa using hr hx0S (1 : ℝ)
  have hdir : (x0 + r) -ᵥ x0 ∈ (affineSpan ℝ S).direction :=
    AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ S hx0_add) (subset_affineSpan ℝ S hx0S)
  simpa [vsub_eq_sub, add_comm x0] using hdir

/-- The recession cone of a real submodule is the submodule itself. -/
theorem Submodule.rayRecessionCone_coe (L : Submodule ℝ E) :
    Set.rayRecessionCone ℝ (L : Set E) = (L : Set E) := by
  ext y
  rw [Set.mem_rayRecessionCone_iff]
  constructor
  · intro hy
    simpa using hy L.zero_mem 1 zero_le_one
  · intro hy x hx t _
    exact L.add_mem hx (L.smul_mem t hy)
