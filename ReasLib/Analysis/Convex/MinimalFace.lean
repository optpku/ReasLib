/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.Real.Basic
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

section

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

/-- A minimal face of an extreme subset is a minimal face of the ambient set and is
contained in the extreme subset. -/
theorem IsMinimalFaceOf.of_isExtreme {P Q F : Set E}
    (hF_min : IsMinimalFaceOf 𝕜 Q F) (hQ : IsExtreme 𝕜 P Q) :
    IsMinimalFaceOf 𝕜 P F ∧ F ⊆ Q := by
  refine ⟨?_, (IsMinimalFaceOf.subset 𝕜 hF_min)⟩
  rw [isMinimalFaceOf_iff 𝕜]
  refine ⟨(IsMinimalFaceOf.nonempty 𝕜 hF_min), hQ.trans (IsMinimalFaceOf.isExtreme 𝕜 hF_min), ?_⟩
  intro G hG_nonempty hG_extreme hGF
  have hGF' : G ⊆ Q := Set.Subset.trans hGF (IsMinimalFaceOf.subset 𝕜 hF_min)
  have hG_extreme_in_E : IsExtreme 𝕜 Q G := hG_extreme.mono hQ.subset hGF'
  exact IsMinimalFaceOf.minimal 𝕜 hF_min hG_nonempty hG_extreme_in_E hGF

end

section

/-- A linear equivalence preserves and reflects extreme subsets. -/
private lemma isExtreme_image_linearEquiv_iff
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (e : E ≃ₗ[ℝ] F) (A B : Set E) :
    IsExtreme ℝ (e '' A) (e '' B) ↔ IsExtreme ℝ A B := by
  -- A linear equivalence identifies the corresponding open segments and memberships.
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro x hxB
      rcases h.subset ⟨x, hxB, rfl⟩ with ⟨y, hyA, hy⟩
      exact e.injective hy ▸ hyA
    · intro x hxA y hyA z hzB hzSegment
      have hzImage : e z ∈ openSegment ℝ (e x) (e y) := by
        have hzImagePrime : e z ∈ e.toAffineMap '' openSegment ℝ x y :=
          ⟨z, hzSegment, rfl⟩
        rw [image_openSegment] at hzImagePrime
        simpa using hzImagePrime
      rcases h.left_mem_of_mem_openSegment
          ⟨x, hxA, rfl⟩ ⟨y, hyA, rfl⟩ ⟨z, hzB, rfl⟩ hzImage with
        ⟨w, hwB, hw⟩
      exact e.injective hw ▸ hwB
  · intro h
    refine ⟨Set.image_mono h.subset, ?_⟩
    rintro _ ⟨x, hxA, rfl⟩ _ ⟨y, hyA, rfl⟩ _ ⟨z, hzB, rfl⟩ hzSegment
    have hzPreimage : z ∈ openSegment ℝ x y := by
      have hzImage : e z ∈ e.toAffineMap '' openSegment ℝ x y := by
        rw [image_openSegment]
        simpa using hzSegment
      rcases hzImage with ⟨w, hwSegment, hw⟩
      exact e.injective hw ▸ hwSegment
    exact ⟨x, h.left_mem_of_mem_openSegment hxA hyA hzB hzPreimage, rfl⟩

/-- A face is inclusion-minimal and nonempty if and only if its image under the linear
equivalence is an inclusion-minimal nonempty face of the image set. -/
theorem LinearEquiv.isMinimalFaceOf_image_iff
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (e : E ≃ₗ[ℝ] F) (A B : Set E) :
    IsMinimalFaceOf ℝ (e '' A) (e '' B) ↔ IsMinimalFaceOf ℝ A B := by
  -- Transport nonemptiness, extremality, and inclusion-minimality through the equivalence.
  rw [isMinimalFaceOf_iff, isMinimalFaceOf_iff]
  constructor
  · rintro ⟨hBne, hBextreme, hminimal⟩
    refine ⟨?_, (isExtreme_image_linearEquiv_iff e A B).mp hBextreme, ?_⟩
    · rcases hBne with ⟨_, x, hxB, rfl⟩
      exact ⟨x, hxB⟩
    · intro G hGne hGextreme hGB x hxB
      have hImageGne : (e '' G).Nonempty := hGne.image e
      have hImageGextreme : IsExtreme ℝ (e '' A) (e '' G) :=
        (isExtreme_image_linearEquiv_iff e A G).mpr hGextreme
      have hImageSubset : e '' G ⊆ e '' B := Set.image_mono hGB
      rcases hminimal hImageGne hImageGextreme hImageSubset ⟨x, hxB, rfl⟩ with
        ⟨y, hyG, hy⟩
      exact e.injective hy ▸ hyG
  · rintro ⟨hBne, hBextreme, hminimal⟩
    refine ⟨hBne.image e, (isExtreme_image_linearEquiv_iff e A B).mpr hBextreme, ?_⟩
    intro G hGne hGextreme hGsub
    let H : Set E := e.symm '' G
    have hImageH : e '' H = G := by
      ext y
      simp [H]
    have hHne : H.Nonempty := hGne.image e.symm
    have hHextreme : IsExtreme ℝ A H := by
      apply (isExtreme_image_linearEquiv_iff e A H).mp
      rwa [hImageH]
    have hHsub : H ⊆ B := by
      rintro x ⟨y, hyG, rfl⟩
      have hyImage : y ∈ e '' B := hGsub hyG
      rcases hyImage with ⟨z, hzB, hz⟩
      have hzy : e.symm y = z := by
        rw [← hz, e.symm_apply_apply]
      rwa [hzy]
    have hBsubH : B ⊆ H := hminimal hHne hHextreme hHsub
    rw [← hImageH]
    exact Set.image_mono hBsubH

end
