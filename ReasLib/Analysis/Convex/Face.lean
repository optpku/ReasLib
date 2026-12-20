/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Changyu Zou, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.ExtremePoints
public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Faces of convex sets

A face is an extreme subset of a convex set. If it contains an interior
point of a segment between two ambient points, it contains both endpoints.
The empty set and the whole set are faces, and singleton faces correspond
to extreme points. The face relation is transitive and restricts to
intermediate convex sets that contain the face.

Faces ordered by inclusion form a complete lattice. Its infimum consists
of the points of the ambient set that belong to every face in the family.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 18.
-/

@[expose] public section

section

variable {𝕜 E : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E] [SMul 𝕜 E]

/-- A face is an extreme subset of a convex set `C`. If a point of an open segment with
endpoints in `C` belongs to the face, then both endpoints belong to the face. -/
def IsFace (C C' : Set E) : Prop :=
  Convex 𝕜 C ∧ IsExtreme 𝕜 C C'

/-- The empty set is a face of every convex set `C`. -/
theorem isFace_empty (C : Set E) (hC : Convex 𝕜 C) :
    IsFace (𝕜 := 𝕜) C (∅ : Set E) := by
  refine ⟨hC, ?_⟩
  refine ⟨by simp, ?_⟩
  intro x hx y hy z hz hseg
  cases hz

/-- Every convex set `C` is a face of itself. -/
theorem isFace_self (C : Set E) (hC : Convex 𝕜 C) : IsFace (𝕜 := 𝕜) C C := by
  exact ⟨hC, IsExtreme.refl (𝕜 := 𝕜) (A := C)⟩

/-- The singleton `{x}` is a face of `C` exactly when `C` is convex and `x` is an extreme point
of `C`. This describes the zero-dimensional faces of a convex set. -/
theorem isFace_singleton_iff_isExtremePoint (C : Set E) (x : E) :
    IsFace (𝕜 := 𝕜) C ({x} : Set E) ↔ (Convex 𝕜 C ∧ IsExtremePoint (𝕜 := 𝕜) C x) := by
  simp [IsFace, isExtremePoint_iff_mem_extremePoints]

/-- A face of a face of a convex set is a face of the ambient convex set. -/
theorem isFace_trans {C C' C'' : Set E} (hC' : IsFace (𝕜 := 𝕜) C C') (hC'' : IsFace (𝕜 := 𝕜) C' C'') :
    IsFace (𝕜 := 𝕜) C C'' := by
  refine ⟨hC'.1, ?_⟩
  exact IsExtreme.trans (hAB := hC'.2) (hBC := hC''.2)

/-- An extreme point of a face of `C` is an extreme point of `C`. -/
theorem isExtremePoint_of_isFace_of_isExtremePoint {C C' : Set E} {x : E} (hC' : IsFace (𝕜 := 𝕜) C C')
    (hx : IsExtremePoint (𝕜 := 𝕜) C' x) : IsExtremePoint (𝕜 := 𝕜) C x := by
  apply (isExtremePoint_iff_mem_extremePoints C x).2
  exact hC'.2.extremePoints_subset_extremePoints
    ((isExtremePoint_iff_mem_extremePoints C' x).1 hx)

/-- If `C'` is a face of `C`, and `D` is a convex set satisfying `C' ⊆ D ⊆ C`, then
`C'` is also a face of `D`. -/
theorem isFace_of_isFace_of_subset {C C' D : Set E} (hC' : IsFace (𝕜 := 𝕜) C C') (hD : Convex 𝕜 D)
    (hC'D : C' ⊆ D) (hDC : D ⊆ C) :
    IsFace (𝕜 := 𝕜) D C' := by
  refine ⟨hD, ?_⟩
  exact IsExtreme.mono (hAC := hC'.2) (hBA := hDC) (hCB := hC'D)

/-- The type of faces of a set `C`, using the predicate `IsFace (𝕜 := 𝕜) C`. -/
def FaceOf (C : Set E) : Type _ :=
  {C' : Set E // IsFace (𝕜 := 𝕜) C C'}

/-- Faces are ordered by inclusion of their carriers. -/
instance FaceOf.instPartialOrder (C : Set E) : PartialOrder (FaceOf (𝕜 := 𝕜) C) where
  le F G := F.1 ⊆ G.1
  le_refl F := by
    intro x hx
    exact hx
  le_trans F G H hFG hGH := by
    intro x hx
    exact hGH (hFG hx)
  le_antisymm F G hFG hGF := by
    apply Subtype.ext
    exact Set.Subset.antisymm hFG hGF

/-- The infimum of a set of faces, defined by intersecting all faces (and `C`). -/
def FaceOf.sInf (C : Set E) (hC : Convex 𝕜 C) (S : Set (FaceOf (𝕜 := 𝕜) C)) :
    FaceOf (𝕜 := 𝕜) C := by
  classical
  refine ⟨⋂ i : Option {F // F ∈ S}, (match i with | none => C | some F => (F.1.1 : Set E)), ?_⟩
  refine ⟨hC, ?_⟩
  refine isExtreme_iInter (A := C) ?_
  intro i
  cases i with
  | none =>
      simpa using (IsExtreme.refl (𝕜 := 𝕜) (A := C))
  | some F =>
      exact F.1.2.2

/-- Membership in `FaceOf.sInf` means lying in `C` and every face in `S`. -/
lemma FaceOf.mem_sInf_iff {C : Set E} (hC : Convex 𝕜 C) (S : Set (FaceOf (𝕜 := 𝕜) C)) {x : E} :
    x ∈ (FaceOf.sInf (𝕜 := 𝕜) C hC S).1 ↔ x ∈ C ∧ ∀ F ∈ S, x ∈ F.1 := by
  classical
  constructor
  · intro hx
    have hx' :
        x ∈ ⋂ i : Option {F // F ∈ S},
          (match i with | none => C | some F => (F.1.1 : Set E)) := by
      simpa [FaceOf.sInf] using! hx
    have hxC : x ∈ C := by
      have := Set.mem_iInter.mp hx' none
      simpa using this
    have hxF : ∀ F ∈ S, x ∈ F.1 := by
      intro F hF
      have hxsome := Set.mem_iInter.mp hx' (some ⟨F, hF⟩)
      simpa using hxsome
    exact ⟨hxC, hxF⟩
  · rintro ⟨hxC, hxF⟩
    have hx' :
        x ∈ ⋂ i : Option {F // F ∈ S},
          (match i with | none => C | some F => (F.1.1 : Set E)) := by
      refine Set.mem_iInter.2 ?_
      intro i
      cases i with
      | none =>
          simpa using hxC
      | some F =>
          have hxF' : x ∈ F.1.1 := hxF F.1 F.2
          simpa using hxF'
    simpa [FaceOf.sInf] using! hx'

/-- Intersecting a family of faces with the ambient set gives its greatest lower bound. -/
lemma FaceOf.isGLB_sInf (C : Set E) (hC : Convex 𝕜 C) (S : Set (FaceOf (𝕜 := 𝕜) C)) :
    IsGLB S (FaceOf.sInf (𝕜 := 𝕜) C hC S) := by
  classical
  refine ⟨?_, ?_⟩
  · intro F hF x hx
    have hx' : x ∈ ⋂ i : Option {F // F ∈ S},
        (match i with | none => C | some F => (F.1.1 : Set E)) := by
      simpa [FaceOf.sInf] using hx
    have hx'' := (Set.mem_iInter.mp hx') (some ⟨F, hF⟩)
    simpa using hx''
  · intro B hB
    have hB' : ∀ F ∈ S, B ≤ F := by
      simpa [lowerBounds] using hB
    intro x hxB
    have hx' : ∀ i : Option {F // F ∈ S},
        x ∈ (match i with | none => C | some F => (F.1.1 : Set E)) := by
      intro i
      cases i with
      | none =>
          exact B.2.2.subset hxB
      | some F =>
          exact (hB' F.1 F.2) hxB
    have hx'' : x ∈ ⋂ i : Option {F // F ∈ S},
        (match i with | none => C | some F => (F.1.1 : Set E)) :=
      Set.mem_iInter_of_mem hx'
    simpa [FaceOf.sInf] using hx''

/-- The complete lattice of faces of a convex set, ordered by inclusion, with infima
given by intersecting the faces with the ambient set. -/
@[implicit_reducible]
def FaceOf.completeLattice (C : Set E) (hC : Convex 𝕜 C) : CompleteLattice (FaceOf (𝕜 := 𝕜) C) :=
  @completeLatticeOfInf (FaceOf (𝕜 := 𝕜) C) (FaceOf.instPartialOrder C)
    ⟨FaceOf.sInf C hC⟩ (FaceOf.isGLB_sInf C hC)

end

/-- The faces of a convex Euclidean set admit a complete lattice whose order is carrier inclusion. -/
theorem faces_completeLattice {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) (hC : Convex ℝ C) :
    ∃ inst : CompleteLattice (FaceOf (𝕜 := ℝ) C),
      ∀ F G : FaceOf (𝕜 := ℝ) C, inst.le F G ↔ F.1 ⊆ G.1 := by
  exact ⟨FaceOf.completeLattice C hC, fun _ _ => Iff.rfl⟩

/-- Transport a face along the EuclideanSpace equivalence. -/
lemma isFace_image_equiv_fin {n : ℕ} {C C' : Set (Fin n → ℝ)}
    (hC' : IsFace (𝕜 := ℝ) C C') :
    IsFace (𝕜 := ℝ)
      ((EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)).symm '' C)
      ((EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)).symm '' C') := by
  let e := EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)
  exact ⟨Convex.affine_image (f := e.symm.toAffineMap) hC'.1,
    hC'.2.image_affineMap e.symm.toAffineMap e.symm.injective⟩
