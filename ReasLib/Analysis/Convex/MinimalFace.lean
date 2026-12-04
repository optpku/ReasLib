/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Order.Minimal

/-!
# Inclusion-minimal nonempty faces

`IsMinimalFaceOf` expresses minimality under inclusion among the nonempty
faces of a set. A singleton is a minimal face exactly when its point is
extreme. Minimal faces pass from an extreme subset to the ambient set, and
linear equivalences preserve and reflect the minimal-face property.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 3.10.
-/

public section

variable (𝕜 : Type*) [Semiring 𝕜] [PartialOrder 𝕜]
variable {E : Type*} [AddCommMonoid E] [SMul 𝕜 E]

/-- A minimal face of `P` over `𝕜` is a nonempty face `F` of `P` that contains no proper
nonempty face of `P`. Faces are represented by `IsExtreme`, and inclusion-minimality by
`Minimal`. -/
abbrev IsMinimalFaceOf (P F : Set E) : Prop :=
  Minimal (fun G : Set E ↦ G.Nonempty ∧ IsExtreme 𝕜 P G) F

/-- A minimal face is nonempty. -/
theorem IsMinimalFaceOf.nonempty {P F : Set E} (h : IsMinimalFaceOf 𝕜 P F) : F.Nonempty :=
  h.1.1

/-- A minimal face is a face. -/
theorem IsMinimalFaceOf.isExtreme {P F : Set E} (h : IsMinimalFaceOf 𝕜 P F) : IsExtreme 𝕜 P F :=
  h.1.2

/-- Any nonempty face of `P` contained in a minimal face `F` coincides with `F`. -/
theorem IsMinimalFaceOf.minimal {P F : Set E} (h : IsMinimalFaceOf 𝕜 P F) {G : Set E}
    (hG_nonempty : G.Nonempty) (hG : IsExtreme 𝕜 P G) (hGF : G ⊆ F) :
    F ⊆ G :=
  h.2 ⟨hG_nonempty, hG⟩ hGF

-- Keep the explicit Fact constructor transparent.
set_option linter.defProp false in
/-- A proof that `F` is a minimal face of `P` gives a `Fact` that `F` is extreme in `P`. -/
@[expose, implicit_reducible]
def IsMinimalFaceOf.fact_isExtreme {P F : Set E} (h : IsMinimalFaceOf 𝕜 P F) :
    Fact (IsExtreme 𝕜 P F) :=
  ⟨h.isExtreme⟩

/-- A set `F` is a minimal face of `P` exactly when it is a nonempty face of `P` and is
contained in each nonempty face of `P` that is contained in `F`. -/
theorem isMinimalFaceOf_iff {P F : Set E} :
    IsMinimalFaceOf 𝕜 P F ↔
      F.Nonempty ∧
        IsExtreme 𝕜 P F ∧ ∀ ⦃G : Set E⦄, G.Nonempty → IsExtreme 𝕜 P G → G ⊆ F → F ⊆ G := by
  simpa [IsMinimalFaceOf, and_assoc] using
    (minimal_subset_iff' :
      Minimal (fun G : Set E ↦ G.Nonempty ∧ IsExtreme 𝕜 P G) F ↔
        (F.Nonempty ∧ IsExtreme 𝕜 P F) ∧
          ∀ ⦃G : Set E⦄, (G.Nonempty ∧ IsExtreme 𝕜 P G) → G ⊆ F → F ⊆ G)

/-- A singleton is a minimal face of `P` exactly when its point is an extreme point of `P`. -/
theorem isMinimalFaceOf_singleton_iff_mem_extremePoints {P : Set E} {x : E} :
    IsMinimalFaceOf 𝕜 P {x} ↔ x ∈ P.extremePoints 𝕜 := by
  constructor
  · intro h
    exact isExtreme_singleton.mp h.isExtreme
  · intro hx
    rw [isMinimalFaceOf_iff]
    refine ⟨⟨x, rfl⟩, isExtreme_singleton.mpr hx, ?_⟩
    -- Every nonempty subset of a singleton contains its point.
    intro G hG _ hsub y hy
    obtain ⟨z, hz⟩ := hG
    have hz_eq := Set.mem_singleton_iff.mp (hsub hz)
    have hy_eq := Set.mem_singleton_iff.mp hy
    exact (hz_eq.trans hy_eq.symm) ▸ hz

/-- A minimal face of `P` is in particular a subset of `P`. -/
theorem IsMinimalFaceOf.subset {P F : Set E} (h : IsMinimalFaceOf 𝕜 P F) : F ⊆ P :=
  h.isExtreme.subset
