/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Translation of closure, interiors, and affine span

Translating a set by the negative of a point reduces membership at that
point to membership at zero. The equivalences cover closure, interior,
relative interior, and affine span.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 6.
-/

public section

open scoped Pointwise

namespace Set

/-- Translating a set preserves membership in `closure` (specialized to translation by `-a`). -/
lemma mem_closure_sub_singleton_iff_zero {E : Type*} [AddGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] (S : Set (E)) (a : E) :
    (a ∈ closure S ↔ (0 : E) ∈ closure (S - ({a} : Set (E)))) := by
  classical
  -- Translate by `-a`.
  let h : (E) ≃ₜ (E) := Homeomorph.subRight a
  constructor
  · intro ha
    have : h a ∈ h '' closure S := ⟨a, ha, rfl⟩
    have : h a ∈ closure (h '' S) := by simpa [h.image_closure] using this
    simpa [h, Set.sub_singleton, sub_eq_add_neg] using this
  · intro h0
    have h0' : (0 : E) ∈ closure (h '' S) := by
      simpa [h, Set.sub_singleton, sub_eq_add_neg] using h0
    -- Pull back the closure statement along the inverse translation.
    have : h.symm 0 ∈ h ⁻¹' closure (h '' S) := by
      change h (h.symm 0) ∈ closure (h '' S)
      simpa using h0'
    have : h.symm 0 ∈ closure (h ⁻¹' (h '' S)) := by
      simpa [h.preimage_closure] using this
    have : h.symm 0 ∈ closure S := by
      simpa [Homeomorph.preimage_image] using this
    have hsymm0 : h.symm (0 : E) = a := by
      simp [h, Homeomorph.subRight]
    simpa [hsymm0] using this

/-- Translating a set preserves membership in `interior` (specialized to translation by `-a`). -/
lemma mem_interior_sub_singleton_iff_zero {E : Type*} [AddGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] (S : Set (E)) (a : E) :
    (a ∈ interior S ↔ (0 : E) ∈ interior (S - ({a} : Set (E)))) := by
  classical
  let h : (E) ≃ₜ (E) := Homeomorph.subRight a
  constructor
  · intro ha
    have : h a ∈ h '' interior S := ⟨a, ha, rfl⟩
    have : h a ∈ interior (h '' S) := by simpa [h.image_interior] using this
    simpa [h, Set.sub_singleton, sub_eq_add_neg] using this
  · intro h0
    have h0' : (0 : E) ∈ interior (h '' S) := by
      simpa [h, Set.sub_singleton, sub_eq_add_neg] using h0
    have : h.symm 0 ∈ h ⁻¹' interior (h '' S) := by
      change h (h.symm 0) ∈ interior (h '' S)
      simpa using h0'
    have : h.symm 0 ∈ interior (h ⁻¹' (h '' S)) := by
      simpa [h.preimage_interior] using this
    have : h.symm 0 ∈ interior S := by
      simpa [Homeomorph.preimage_image] using this
    have hsymm0 : h.symm (0 : E) = a := by
      simp [h, Homeomorph.subRight]
    simpa [hsymm0] using this

/-- Translating a set preserves membership in `intrinsicInterior`. -/
lemma mem_intrinsicInterior_sub_singleton_iff_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Set (E))
    (a : E) :
    (a ∈ intrinsicInterior ℝ S ↔
        (0 : E) ∈ intrinsicInterior ℝ (S - ({a} : Set (E)))) := by
  classical
  -- Use the affine isometry `x ↦ x - a`.
  let e : (E) ≃ᵃⁱ[ℝ] (E) := AffineIsometryEquiv.vaddConst ℝ (-a)
  have himage :
      intrinsicInterior ℝ ((fun x : E => x - a) '' S) =
        (fun x : E => x - a) '' intrinsicInterior ℝ S := by
    simpa [e, sub_eq_add_neg] using
      (e.toAffineIsometry.intrinsicInterior_image S)
  constructor
  · intro ha
    have h0image : (0 : E) ∈ (fun x : E => x - a) '' intrinsicInterior ℝ S :=
      ⟨a, ha, by simp⟩
    have h0ii : (0 : E) ∈ intrinsicInterior ℝ ((fun x : E => x - a) '' S) := by
      rw [himage]
      exact h0image
    -- Rewrite the target set as a translate image.
    -- Avoid `simp` to prevent typeclass inference timeouts on `affineSpan`.
    -- `S - {a} = (fun x => x - a) '' S`.
    rw [Set.sub_singleton]
    exact h0ii
  · intro h0
    have h0ii : (0 : E) ∈ intrinsicInterior ℝ ((fun x : E => x - a) '' S) := by
      -- `S - {a} = (fun x => x - a) '' S`.
      have h0' := h0
      rw [Set.sub_singleton] at h0'
      exact h0'
    have h0image : (0 : E) ∈ (fun x : E => x - a) '' intrinsicInterior ℝ S := by
      have h0ii' := h0ii
      rw [himage] at h0ii'
      exact h0ii'
    rcases h0image with ⟨x, hx, hx0⟩
    have : x = a := by simpa using sub_eq_zero.1 hx0
    exact this ▸ hx

/-- Translating a set preserves membership in its `affineSpan`. -/
lemma mem_affineSpan_sub_singleton_iff_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (S : Set (E)) (a : E) :
    (a ∈ (affineSpan ℝ S : Set (E)) ↔
        (0 : E) ∈
          (affineSpan ℝ (S - ({a} : Set (E))) : Set (E))) := by
  classical
  let e : (E) ≃ᵃ[ℝ] (E) := AffineEquiv.vaddConst ℝ (-a)
  let f : (E) →ᵃ[ℝ] (E) := (↑e : (E) →ᵃ[ℝ] (E))
  -- Map `affineSpan` across the translation affine equivalence.
  have hmap :
      AffineSubspace.map f (affineSpan ℝ S) = affineSpan ℝ (f '' S) := by
    simpa using (AffineSubspace.map_span (f := f) S)
  constructor
  · intro ha
    have : (0 : E) ∈ AffineSubspace.map f (affineSpan ℝ S) := by
      refine (AffineSubspace.mem_map).2 ?_
      refine ⟨a, ha, ?_⟩
      simp [f, e]
    have : (0 : E) ∈ (affineSpan ℝ (f '' S) : Set (E)) := by
      simpa [hmap] using this
    simpa [f, e, Set.sub_singleton, sub_eq_add_neg] using this
  · intro h0
    have : (0 : E) ∈ (affineSpan ℝ (f '' S) : Set (E)) := by
      simpa [f, e, Set.sub_singleton, sub_eq_add_neg] using h0
    have : (0 : E) ∈ AffineSubspace.map f (affineSpan ℝ S) := by
      simpa [hmap] using this
    rcases (AffineSubspace.mem_map).1 this with ⟨x, hx, hx0⟩
    have : x = a := by
      have : x + (-a) = 0 := by simpa [f, e] using hx0
      simpa [sub_eq_add_neg] using (eq_neg_of_add_eq_zero_left this)
    simpa [this] using hx

end Set
