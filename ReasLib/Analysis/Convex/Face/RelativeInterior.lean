/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Changyu Zou, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Face
public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean
public import ReasLib.Analysis.Convex.RelativeBoundary
import ReasLib.Analysis.AffineSpace.Hyperplane
import ReasLib.Analysis.Convex.ExposedFace
import ReasLib.Analysis.Convex.SupportingHyperplane

/-!
# Faces and relative interiors

If a face meets the relative interior of a subset of the ambient set, it contains
that subset. Convex faces are relatively closed in the ambient set, and a proper
convex face of a convex set has smaller affine dimension and lies in its relative
boundary.

For a nonempty Euclidean convex set, the relative interiors of its nonempty convex
faces partition the set into maximal relatively open convex subsets. In particular,
every relative boundary point of a closed convex set belongs to the relative
interior of a proper face.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 18.
-/

public section

/-- If the relative interior of a subset `D` of a Euclidean convex set `C` meets a face `C'`
of `C`, then `D` is contained in `C'`. -/
theorem subset_of_isFace_of_convex_of_euclideanRelativeInterior_inter {n : ℕ}
    {C C' D : Set (EuclideanSpace ℝ (Fin n))} (hC' : IsFace (𝕜 := ℝ) C C')
    (hDC : D ⊆ C) (hri : (euclideanRelativeInterior n D ∩ C').Nonempty) :
    D ⊆ C' := by
  rcases hri with ⟨z, hz⟩
  rcases hz with ⟨hzri, hzC'⟩
  intro x hxD
  by_cases hxz : x = z
  · simpa [hxz] using hzC'
  · rcases exists_mem_openSegment_of_mem_euclideanRelativeInterior (z := z) (x := x) hzri hxD hxz
      with ⟨y, hyD, hzseg⟩
    have hxC : x ∈ C := hDC hxD
    have hyC : y ∈ C := hDC hyD
    exact hC'.2.left_mem_of_mem_openSegment hxC hyC hzC' hzseg

/-- The affine span of `C ∩ closure C'` equals the affine span of `C'` when `C' ⊆ C`. -/
private lemma affineSpan_inter_closure_eq_affineSpan {n : ℕ}
    {C C' : Set (EuclideanSpace ℝ (Fin n))} (hC' : C' ⊆ C) :
    affineSpan ℝ (C ∩ closure C') = affineSpan ℝ C' := by
  have hspan : affineSpan ℝ (closure C') = affineSpan ℝ C' := by
    simpa using (affineSpan_closure_eq (n := n) C')
  apply le_antisymm
  · have hmono :
      affineSpan ℝ (C ∩ closure C') ≤ affineSpan ℝ (closure C') := by
        exact affineSpan_mono ℝ (by intro x hx; exact hx.2)
    simpa [hspan] using hmono
  · have hsubset : C' ⊆ C ∩ closure C' := by
      intro x hx
      exact ⟨hC' hx, subset_closure hx⟩
    exact affineSpan_mono ℝ hsubset

/-- A convex face `C'` of `C` is relatively closed in `C`, so it equals `C ∩ closure C'`. -/
theorem isFace_eq_inter_closure {n : ℕ} {C C' : Set (EuclideanSpace ℝ (Fin n))}
    (hC' : IsFace (𝕜 := ℝ) C C') (hC'conv : Convex ℝ C') :
    C' = C ∩ closure C' := by
  by_cases hC'empty : C' = ∅
  · simp [hC'empty]
  have hC'ne : C'.Nonempty := Set.nonempty_iff_ne_empty.mpr hC'empty
  apply le_antisymm
  · intro x hx
    exact ⟨hC'.2.subset hx, subset_closure hx⟩
  · let D : Set (EuclideanSpace ℝ (Fin n)) := C ∩ closure C'
    have hC'subD : C' ⊆ D := by
      intro x hx
      exact ⟨hC'.2.subset hx, subset_closure hx⟩
    have haff : affineSpan ℝ D = affineSpan ℝ C' :=
      affineSpan_inter_closure_eq_affineSpan (C := C) (C' := C') hC'.2.subset
    have hriC' : (euclideanRelativeInterior n C').Nonempty :=
      euclideanRelativeInterior_nonempty_of_convex_of_nonempty hC'conv hC'ne
    rcases hriC' with ⟨z, hzri⟩
    have hzC' : z ∈ C' := (euclideanRelativeInterior_subset_closure n C').1 hzri
    have hzriD : z ∈ euclideanRelativeInterior n D :=
      (euclideanRelativeInterior_mono_of_subset_of_affineSpan_eq
        (A := C') (B := D) hC'subD haff.symm) hzri
    have hri : (euclideanRelativeInterior n D ∩ C').Nonempty :=
      ⟨z, ⟨hzriD, hzC'⟩⟩
    have hDsub : D ⊆ C' :=
      subset_of_isFace_of_convex_of_euclideanRelativeInterior_inter
        (C := C) (C' := C') (D := D) hC' (by intro x hx; exact hx.1) hri
    intro x hx
    exact hDsub hx

/-- A convex face of a closed convex set in Euclidean space is closed. -/
theorem isClosed_of_isFace {n : ℕ} {C C' : Set (EuclideanSpace ℝ (Fin n))}
    (hC' : IsFace (𝕜 := ℝ) C C') (hC'conv : Convex ℝ C') (hC : IsClosed C) :
    IsClosed C' := by
  have hEq : C' = C ∩ closure C' :=
    isFace_eq_inter_closure (C := C) (C' := C') hC' hC'conv
  have hclosed : IsClosed (C ∩ closure C') := hC.inter isClosed_closure
  exact hEq ▸ hclosed

/-- If `C'` and `D` are faces of `C` and `ri D` meets `C'`, then `D ⊆ C'`. -/
lemma subset_of_isFace_of_isFace_of_ri_inter {n : ℕ}
    {C C' D : Set (EuclideanSpace ℝ (Fin n))} (hC' : IsFace (𝕜 := ℝ) C C')
    (hD : IsFace (𝕜 := ℝ) C D)
    (hri : (euclideanRelativeInterior n D ∩ C').Nonempty) :
    D ⊆ C' := by
  exact subset_of_isFace_of_convex_of_euclideanRelativeInterior_inter
    (C := C) (C' := C') (D := D) hC' hD.2.subset hri

/-- If `C'` and `C''` are faces of a convex set `C` such that `ri C'` and `ri C''`
have a point in common, then actually `C' = C''`. -/
theorem isFace_eq_of_euclideanRelativeInterior_inter {n : ℕ}
    {C C' C'' : Set (EuclideanSpace ℝ (Fin n))} (hC' : IsFace (𝕜 := ℝ) C C')
    (hC'' : IsFace (𝕜 := ℝ) C C'')
    (hri : (euclideanRelativeInterior n C' ∩ euclideanRelativeInterior n C'').Nonempty) :
    C' = C'' := by
  rcases hri with ⟨z, hz⟩
  have hzC' : z ∈ C' := (euclideanRelativeInterior_subset_closure n C').1 hz.1
  have hzC'' : z ∈ C'' := (euclideanRelativeInterior_subset_closure n C'').1 hz.2
  have hriC''C' : (euclideanRelativeInterior n C'' ∩ C').Nonempty :=
    ⟨z, ⟨hz.2, hzC'⟩⟩
  have hriC'C'' : (euclideanRelativeInterior n C' ∩ C'').Nonempty :=
    ⟨z, ⟨hz.1, hzC''⟩⟩
  have hsub1 : C'' ⊆ C' :=
    subset_of_isFace_of_isFace_of_ri_inter (C := C) (C' := C') (D := C'') hC' hC'' hriC''C'
  have hsub2 : C' ⊆ C'' :=
    subset_of_isFace_of_isFace_of_ri_inter (C := C) (C' := C'') (D := C') hC'' hC' hriC'C''
  exact Set.Subset.antisymm hsub2 hsub1

/-- If `ri C` meets a face `C'`, then `C' = C`. -/
lemma isFace_eq_of_euclideanRelativeInterior_inter_self {n : ℕ}
    {C C' : Set (EuclideanSpace ℝ (Fin n))} (hC' : IsFace (𝕜 := ℝ) C C')
    (hri : (euclideanRelativeInterior n C ∩ C').Nonempty) :
    C' = C := by
  have hsub : C ⊆ C' :=
    subset_of_isFace_of_convex_of_euclideanRelativeInterior_inter
      (C := C) (C' := C') (D := C) hC' (by intro x hx; exact hx) hri
  exact Set.Subset.antisymm hC'.2.subset hsub

/-- Let `C` be a convex set, and let `C'` be a face of `C` other than `C` itself.
Then `C'` is entirely contained in the relative boundary of `C`. -/
theorem isFace_subset_euclideanRelativeBoundary_of_ne {n : ℕ}
    {C C' : Set (EuclideanSpace ℝ (Fin n))} (hC' : IsFace (𝕜 := ℝ) C C') (hne : C' ≠ C) :
    C' ⊆ euclideanRelativeBoundary n C := by
  intro x hxC'
  have hxC : x ∈ C := hC'.2.subset hxC'
  have hxcl : x ∈ closure C := subset_closure hxC
  have hxnotri : x ∉ euclideanRelativeInterior n C := by
    intro hxri
    have hri : (euclideanRelativeInterior n C ∩ C').Nonempty :=
      ⟨x, ⟨hxri, hxC'⟩⟩
    exact hne (isFace_eq_of_euclideanRelativeInterior_inter_self hC' hri)
  simpa [euclideanRelativeBoundary] using And.intro hxcl hxnotri

/-- A proper nonempty convex face of a Euclidean convex set has smaller affine dimension
than the ambient set, measured by the finrank of the direction of the affine span. -/
theorem finrank_direction_affineSpan_lt_of_isFace_ne {n : ℕ}
    {C C' : Set (EuclideanSpace ℝ (Fin n))} (hC' : IsFace (𝕜 := ℝ) C C') (hne : C' ≠ C)
    (hC'conv : Convex ℝ C') (hC'ne : C'.Nonempty) (hCne : C.Nonempty) :
    Module.finrank ℝ (affineSpan ℝ C').direction < Module.finrank ℝ (affineSpan ℝ C).direction := by
  exact euclidean_dim_lt_of_convex_subset_relativeBoundary n C' C hC'conv hC'.1 hC'ne hCne
    (isFace_subset_euclideanRelativeBoundary_of_ne (C := C) (C' := C') hC' hne)

/-- There is no infinite strictly decreasing sequence of convex face carriers of a Euclidean
convex set. -/
theorem not_exists_faces_strictlyDecreasingChain {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n))) :
    ¬ ∃ f : ℕ → Set (EuclideanSpace ℝ (Fin n)),
        (∀ k, IsFace (𝕜 := ℝ) C (f k)) ∧ (∀ k, Convex ℝ (f k)) ∧ (∀ k, f (k + 1) ⊂ f k) := by
  rintro ⟨f, hfFace, hfConvex, hfChain⟩
  let d : ℕ → ℕ := fun k =>
    Module.finrank ℝ (affineSpan ℝ (f k)).direction
  have hdim : ∀ k, d (k + 1) < d k := by
    intro k
    have hsubsetCk : f k ⊆ C := (hfFace k).2.subset
    have hsubset : f (k + 1) ⊆ f k :=
      (Set.ssubset_iff_subset_ne).1 (hfChain k) |>.1
    have hExtreme : IsExtreme ℝ (f k) (f (k + 1)) :=
      IsExtreme.mono (hAC := (hfFace (k + 1)).2) (hBA := hsubsetCk) (hCB := hsubset)
    have hFace' : IsFace (𝕜 := ℝ) (f k) (f (k + 1)) := ⟨hfConvex k, hExtreme⟩
    have hne : f (k + 1) ≠ f k :=
      (Set.ssubset_iff_subset_ne).1 (hfChain k) |>.2
    have hCne : (f k).Nonempty := Set.nonempty_of_ssubset' (hfChain k)
    have hC'ne : (f (k + 1)).Nonempty := Set.nonempty_of_ssubset' (hfChain (k + 1))
    exact
      finrank_direction_affineSpan_lt_of_isFace_ne (C := f k) (C' := f (k + 1)) hFace' hne
        (hfConvex (k + 1)) hC'ne hCne
  have hne : (Set.range d).Nonempty := ⟨d 0, ⟨0, rfl⟩⟩
  set m : ℕ := WellFounded.min Nat.lt_wfRel.wf (Set.range d) hne
  have hm_mem : m ∈ Set.range d := by
    simpa [m] using (WellFounded.min_mem Nat.lt_wfRel.wf (Set.range d) hne)
  rcases hm_mem with ⟨k, hk⟩
  have hmk : d (k + 1) < m := by
    simpa [hk] using hdim k
  have hmem : d (k + 1) ∈ Set.range d := ⟨k + 1, rfl⟩
  exact WellFounded.not_lt_min Nat.lt_wfRel.wf (Set.range d) hmem hmk

open scoped Matrix

/-- The collection `𝓤` of all relative interiors of nonempty convex faces of a convex set `C`
in `ℝⁿ`. -/
@[expose] def faceRelativeInteriors (n : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) :
    Set (Set (EuclideanSpace ℝ (Fin n))) :=
  {U | ∃ F : Set (EuclideanSpace ℝ (Fin n)),
    IsFace (𝕜 := ℝ) C F ∧ F.Nonempty ∧ Convex ℝ F ∧ U = euclideanRelativeInterior n F}

/-- A set belongs to the family of relative interiors of faces of `C` exactly when it is
the relative interior of a nonempty convex face of `C`. -/
lemma mem_faceRelativeInteriors_iff {n : ℕ} {C U : Set (EuclideanSpace ℝ (Fin n))} :
    U ∈ faceRelativeInteriors n C ↔
      ∃ F : Set (EuclideanSpace ℝ (Fin n)),
        IsFace (𝕜 := ℝ) C F ∧ F.Nonempty ∧ Convex ℝ F ∧ U = euclideanRelativeInterior n F :=
  Iff.rfl

/-- If two elements of `faceRelativeInteriors` meet, then they are equal. -/
lemma faceRelativeInteriors_eq_of_nonempty_inter {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {U V : Set (EuclideanSpace ℝ (Fin n))}
    (hU : U ∈ faceRelativeInteriors n C) (hV : V ∈ faceRelativeInteriors n C)
    (hUV : (U ∩ V).Nonempty) : U = V := by
  rcases hU with ⟨F, hFface, _hFne, _hFconv, rfl⟩
  rcases hV with ⟨G, hGface, _hGne, _hGconv, rfl⟩
  have hri : (euclideanRelativeInterior n F ∩ euclideanRelativeInterior n G).Nonempty := by
    simpa using hUV
  have hFG : F = G :=
    isFace_eq_of_euclideanRelativeInterior_inter (C := C) hFface hGface hri
  simp [hFG]

/-- Any relatively open convex subset of `C` is contained in a member of `faceRelativeInteriors`. -/
lemma exists_faceRelativeInteriors_superset_of_relOpenConvex {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCne : C.Nonempty) (hC : Convex ℝ C)
    {D : Set (EuclideanSpace ℝ (Fin n))}
    (hDC : D ⊆ C) (hDconv : Convex ℝ D) (hDopen : euclideanRelativelyOpen n D) :
    ∃ U ∈ faceRelativeInteriors n C, D ⊆ U := by
  classical
  by_cases hDempty : D = ∅
  · refine ⟨euclideanRelativeInterior n C, ?_, ?_⟩
    · exact ⟨C, isFace_self (𝕜 := ℝ) C hC, hCne, hC, rfl⟩
    · simp [hDempty]
  have hDne : D.Nonempty := by
    by_contra hDne
    exact hDempty (Set.not_nonempty_iff_eq_empty.mp hDne)
  let S : Set (FaceOf (𝕜 := ℝ) C) := {F | D ⊆ F.1 ∧ Convex ℝ F.1}
  let Fmin : FaceOf (𝕜 := ℝ) C := FaceOf.sInf (𝕜 := ℝ) C hC S
  let Cmin : Set (EuclideanSpace ℝ (Fin n)) := Fmin.1
  have hCminface : IsFace (𝕜 := ℝ) C Cmin := Fmin.2
  have hDCmin : D ⊆ Cmin := by
    intro x hx
    have hxC : x ∈ C := hDC hx
    have hxF : ∀ F ∈ S, x ∈ F.1 := by
      intro F hF
      exact (hF.1) hx
    have hxCmin :
        x ∈ (FaceOf.sInf (𝕜 := ℝ) C hC S).1 :=
      (FaceOf.mem_sInf_iff (𝕜 := ℝ) (C := C) hC S).2 ⟨hxC, hxF⟩
    simpa [Cmin, Fmin] using hxCmin
  have hCminconv : Convex ℝ Cmin := by
    intro x hx y hy a b ha hb hab
    have hx' : x ∈ (FaceOf.sInf (𝕜 := ℝ) C hC S).1 := by
      simpa [Cmin, Fmin] using hx
    have hy' : y ∈ (FaceOf.sInf (𝕜 := ℝ) C hC S).1 := by
      simpa [Cmin, Fmin] using hy
    rcases (FaceOf.mem_sInf_iff (𝕜 := ℝ) (C := C) hC S).1 hx' with ⟨hxC, hxF⟩
    rcases (FaceOf.mem_sInf_iff (𝕜 := ℝ) (C := C) hC S).1 hy' with ⟨hyC, hyF⟩
    have hxyC : a • x + b • y ∈ C := hC hxC hyC ha hb hab
    have hxyF : ∀ F ∈ S, a • x + b • y ∈ F.1 := by
      intro F hF
      have hFconv : Convex ℝ F.1 := hF.2
      exact hFconv (hxF F hF) (hyF F hF) ha hb hab
    have hxy :
        a • x + b • y ∈ (FaceOf.sInf (𝕜 := ℝ) C hC S).1 :=
      (FaceOf.mem_sInf_iff (𝕜 := ℝ) (C := C) hC S).2 ⟨hxyC, hxyF⟩
    simpa [Cmin, Fmin] using hxy
  have hDCmin_closure : D ⊆ closure Cmin := by
    intro x hx
    exact subset_closure (hDCmin hx)
  have hDnot : ¬ D ⊆ euclideanRelativeBoundary n Cmin := by
    intro hDbound
    have hDdisj : Disjoint D (intrinsicInterior ℝ Cmin) := by
      refine Set.disjoint_left.2 ?_
      intro x hxD hxInt
      have hxri : x ∈ euclideanRelativeInterior n Cmin :=
        (intrinsicInterior_subset_euclideanRelativeInterior n Cmin) hxInt
      have hxrb : x ∈ euclideanRelativeBoundary n Cmin := hDbound hxD
      have hxnotri : x ∉ euclideanRelativeInterior n Cmin := by
        have hxrb' : x ∈ closure Cmin ∧ x ∉ euclideanRelativeInterior n Cmin := by
          simpa [euclideanRelativeBoundary] using hxrb
        exact hxrb'.2
      exact hxnotri hxri
    let E := EuclideanSpace ℝ (Fin n)
    let e : E ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)
    let Cfun : Set (Fin n → ℝ) := e '' Cmin
    let Dfun : Set (Fin n → ℝ) := e '' D
    have hCfunconv : Convex ℝ Cfun := hCminconv.linear_image e.toLinearMap
    have hDfunconv : Convex ℝ Dfun := hDconv.linear_image e.toLinearMap
    have hDfunne : Dfun.Nonempty := hDne.image e
    have hDfunsub : Dfun ⊆ Cfun := by
      intro y hy
      rcases hy with ⟨x, hxD, rfl⟩
      exact ⟨x, hDCmin hxD, rfl⟩
    have hriCfun : intrinsicInterior ℝ Cfun = e '' intrinsicInterior ℝ Cmin := by
      simpa [Cfun] using (ContinuousLinearEquiv.image_intrinsicInterior (e := e) (s := Cmin))
    have hDfun_disj : Disjoint Dfun (intrinsicInterior ℝ Cfun) := by
      refine Set.disjoint_left.2 ?_
      intro y hyD hyI
      rcases hyD with ⟨x, hxD, rfl⟩
      have hyI' : e x ∈ e '' intrinsicInterior ℝ Cmin := by
        simpa [hriCfun] using hyI
      rcases hyI' with ⟨x', hx'I, hEq⟩
      have hxEq : x = x' := e.injective (by simpa using hEq.symm)
      have hxI : x ∈ intrinsicInterior ℝ Cmin := by simpa [hxEq] using hx'I
      exact (Set.disjoint_left.1 hDdisj) hxD hxI
    have hsupport :
        ∃ Hfun, IsNontrivialSupportingHyperplane n Cfun Hfun ∧ Dfun ⊆ Hfun := by
      exact
        (IsNontrivialSupportingHyperplane.exists_containing_iff_disjoint_intrinsicInterior (n := n)
            (C := Cfun) (D := Dfun) hCfunconv hDfunne hDfunconv hDfunsub).2 hDfun_disj
    rcases hsupport with ⟨Hfun, hHnontriv, hDHfun⟩
    rcases hHnontriv with ⟨hHsupport, hCfunnot⟩
    rcases hHsupport with ⟨b, β, _hb0, hHdef, hC_le, hx0⟩
    let f : E →ₗ[ℝ] ℝ := (dotProductLinear n b) ∘ₗ e.toLinearMap
    have hfle : ∀ x ∈ Cmin, f x ≤ β := by
      intro x hxCmin
      have hxCfun : e x ∈ Cfun := ⟨x, hxCmin, rfl⟩
      have hxle : e x ⬝ᵥ b ≤ β := hC_le (e x) hxCfun
      simpa [f, dotProductLinear] using hxle
    have hf_eq : ∃ x0 ∈ Cmin, f x0 = β := by
      rcases hx0 with ⟨x0, hx0Cfun, hx0Eq⟩
      rcases hx0Cfun with ⟨x0', hx0'Cmin, rfl⟩
      refine ⟨x0', hx0'Cmin, ?_⟩
      simpa [f, dotProductLinear] using hx0Eq
    have hmax_eq : maximizers Cmin f = Cmin ∩ {x | f x = β} :=
      maximizers_eq_inter_levelset_of_le_of_exists_eq (C := Cmin) (h := f) hfle hf_eq
    have hDsubset_max : D ⊆ maximizers Cmin f := by
      intro x hxD
      have hxCmin : x ∈ Cmin := hDCmin hxD
      have hxDfun : e x ∈ Dfun := ⟨x, hxD, rfl⟩
      have hxHfun : e x ∈ Hfun := hDHfun hxDfun
      have hxEq : e x ⬝ᵥ b = β := by simpa [hHdef] using hxHfun
      have hxEq' : f x = β := by simpa [f, dotProductLinear] using hxEq
      have hxmem : x ∈ Cmin ∩ {x | f x = β} := ⟨hxCmin, hxEq'⟩
      simpa [hmax_eq] using hxmem
    have hFface : IsFace (𝕜 := ℝ) Cmin (maximizers Cmin f) :=
      isFace_maximizers (C := Cmin) (h := f) hCminconv
    have hFfaceC : IsFace (𝕜 := ℝ) C (maximizers Cmin f) :=
      isFace_trans hCminface hFface
    let F' : FaceOf (𝕜 := ℝ) C := ⟨maximizers Cmin f, hFfaceC⟩
    have hF'conv : Convex ℝ (maximizers Cmin f) :=
      convex_maximizers (C := Cmin) (h := f) hCminconv
    have hF'inS : F' ∈ S := by
      exact ⟨hDsubset_max, hF'conv⟩
    have hCminsubset : Cmin ⊆ maximizers Cmin f := by
      have hGLB := FaceOf.isGLB_sInf (𝕜 := ℝ) (C := C) hC S
      have hle : Fmin ≤ F' := hGLB.1 hF'inS
      exact hle
    have hCfunsub : Cfun ⊆ Hfun := by
      intro y hyCfun
      rcases hyCfun with ⟨x, hxCmin, rfl⟩
      have hxmax : x ∈ maximizers Cmin f := hCminsubset hxCmin
      have hxmem : x ∈ Cmin ∩ {x | f x = β} := by
        simpa [hmax_eq] using hxmax
      have hxEq : f x = β := hxmem.2
      have hxEq' : e x ⬝ᵥ b = β := by simpa [f, dotProductLinear] using hxEq
      simpa [hHdef] using hxEq'
    exact hCfunnot hCfunsub
  have hri_subset :
      euclideanRelativeInterior n D ⊆ euclideanRelativeInterior n Cmin :=
    relativeInterior_subset_of_subset_closure_not_subset_relativeBoundary n Cmin D
      hCminconv hDconv hDCmin_closure hDnot
  have hDsubsetri : D ⊆ euclideanRelativeInterior n Cmin := by
    intro x hx
    have hx' : x ∈ euclideanRelativeInterior n D := by
      rw [hDopen]
      exact hx
    exact hri_subset hx'
  have hCminne : Cmin.Nonempty := hDne.mono hDCmin
  refine ⟨euclideanRelativeInterior n Cmin, ?_, ?_⟩
  · exact ⟨Cmin, hCminface, hCminne, hCminconv, rfl⟩
  · exact hDsubsetri

/-- The union of `faceRelativeInteriors` is the ambient convex set. -/
lemma faceRelativeInteriors_sUnion_eq {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCne : C.Nonempty) (hC : Convex ℝ C) :
    Set.sUnion (faceRelativeInteriors n C) = C := by
  classical
  apply Set.Subset.antisymm
  · intro x hx
    rcases hx with ⟨U, hU, hxU⟩
    rcases hU with ⟨F, hFface, _hFne, _hFconv, hUeq⟩
    have hxri : x ∈ euclideanRelativeInterior n F := by simpa [hUeq] using hxU
    have hxF : x ∈ F := (euclideanRelativeInterior_subset_closure n F).1 hxri
    exact hFface.2.subset hxF
  · intro x hxC
    have hDsubset : ({x} : Set (EuclideanSpace ℝ (Fin n))) ⊆ C := by
      intro y hy
      have hyx : y = x := by simpa [Set.mem_singleton_iff] using hy
      simpa [hyx] using hxC
    have hDconv : Convex ℝ ({x} : Set (EuclideanSpace ℝ (Fin n))) := by
      exact convex_singleton x
    have hDopen : euclideanRelativelyOpen n ({x} : Set (EuclideanSpace ℝ (Fin n))) :=
      euclideanRelativelyOpen_singleton n x
    rcases
        exists_faceRelativeInteriors_superset_of_relOpenConvex (C := C) hCne hC hDsubset hDconv
          hDopen with ⟨U, hU, hDU⟩
    have hxU : x ∈ U := hDU (by simp)
    exact ⟨U, hU, hxU⟩

/-- Elements of `faceRelativeInteriors` are maximal relatively open convex subsets of `C`. -/
lemma faceRelativeInteriors_maximal {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hCne : C.Nonempty) (hC : Convex ℝ C)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : U ∈ faceRelativeInteriors n C)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hDC : D ⊆ C) (hDconv : Convex ℝ D)
    (hDopen : euclideanRelativelyOpen n D) (hUD : U ⊆ D) : D = U := by
  classical
  have hUne : U.Nonempty := by
    rcases hU with ⟨F, _hFface, hFne, hFconv, rfl⟩
    exact euclideanRelativeInterior_nonempty_of_convex_of_nonempty hFconv hFne
  rcases
      exists_faceRelativeInteriors_superset_of_relOpenConvex (C := C) hCne hC hDC hDconv hDopen with
    ⟨U', hU', hDU'⟩
  have hUsubsetU' : U ⊆ U' := Set.Subset.trans hUD hDU'
  have hnonempty : (U ∩ U').Nonempty := by
    rcases hUne with ⟨x, hxU⟩
    exact ⟨x, hxU, hUsubsetU' hxU⟩
  have hEq : U = U' := faceRelativeInteriors_eq_of_nonempty_inter hU hU' hnonempty
  have hDU : D ⊆ U := by simpa [hEq] using hDU'
  exact Set.Subset.antisymm hDU hUD

/-- Let `C` be a non-empty convex set, and let `𝓤` be the collection of all relative
interiors of non-empty convex faces of `C`. Then `𝓤` is a partition of `C` (pairwise disjoint with union
equal to `C`). Every relatively open convex subset of `C` is contained in some element of `𝓤`, and
the sets in `𝓤` are the maximal relatively open convex subsets of `C`. -/
theorem faceRelativeInteriors_pairwiseDisjoint_and_sUnion_eq_and_maximal {n : ℕ}
    (C : Set (EuclideanSpace ℝ (Fin n))) (hCne : C.Nonempty) (hC : Convex ℝ C) :
    Set.Pairwise (faceRelativeInteriors n C) Disjoint ∧
      Set.sUnion (faceRelativeInteriors n C) = C ∧
        (∀ D : Set (EuclideanSpace ℝ (Fin n)),
          D ⊆ C → Convex ℝ D → euclideanRelativelyOpen n D →
            ∃ U ∈ faceRelativeInteriors n C, D ⊆ U) ∧
          (∀ U ∈ faceRelativeInteriors n C,
            ∀ D : Set (EuclideanSpace ℝ (Fin n)),
              D ⊆ C → Convex ℝ D → euclideanRelativelyOpen n D → U ⊆ D → D = U) := by
  classical
  refine ⟨?_, ?_⟩
  · intro U hU V hV hUV
    by_contra hdisj
    have hnonempty : (U ∩ V).Nonempty :=
      (Set.not_disjoint_iff_nonempty_inter).1 hdisj
    exact hUV (faceRelativeInteriors_eq_of_nonempty_inter hU hV hnonempty)
  · refine ⟨faceRelativeInteriors_sUnion_eq (C := C) hCne hC, ?_⟩
    refine ⟨?_, ?_⟩
    · intro D hDC hDconv hDopen
      exact
        exists_faceRelativeInteriors_superset_of_relOpenConvex (C := C) hCne hC hDC hDconv hDopen
    · intro U hU D hDC hDconv hDopen hUD
      exact
        faceRelativeInteriors_maximal (C := C) hCne hC hU hDC hDconv hDopen hUD

/-- Faces in `Fin n → ℝ` satisfy `C' = C ∩ closure C'`. -/
lemma isFace_eq_inter_closure_fin {n : ℕ} {C C' : Set (Fin n → ℝ)}
    (hC' : IsFace (𝕜 := ℝ) C C') (hC'conv : Convex ℝ C') :
    C' = C ∩ closure C' := by
  classical
  let e := (EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ))
  let Ce : Set (EuclideanSpace ℝ (Fin n)) := e.symm '' C
  let C'e : Set (EuclideanSpace ℝ (Fin n)) := e.symm '' C'
  have hC'e_face : IsFace (𝕜 := ℝ) Ce C'e :=
    isFace_image_equiv_fin (n := n) (C := C) (C' := C') hC'
  have hC'e_conv : Convex ℝ C'e :=
    Convex.affine_image (f := e.symm.toAffineMap) hC'conv
  have hEqE :
      C'e = Ce ∩ closure C'e :=
    isFace_eq_inter_closure (n := n) (C := Ce) (C' := C'e) hC'e_face hC'e_conv
  have himageC' : e '' C'e = C' := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    · intro hx
      exact ⟨e.symm x, ⟨x, hx, rfl⟩, by simp⟩
  have himageC : e '' Ce = C := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    · intro hx
      exact ⟨e.symm x, ⟨x, hx, rfl⟩, by simp⟩
  have himageCl : e '' closure C'e = closure C' := by
    have := (Homeomorph.image_closure (h := e.toHomeomorph) (s := C'e))
    simpa [himageC'] using this
  have himageInter :
      e '' (Ce ∩ closure C'e) = C ∩ closure C' := by
    simpa [himageC, himageCl] using (Set.image_inter (f := e) (s := Ce) (t := closure C'e) e.injective)
  have hEqE' : e '' C'e = e '' (Ce ∩ closure C'e) := by
    exact congrArg (fun s => e '' s) hEqE
  have hEqE'' : C' = C ∩ closure C' := by
    calc
      C' = e '' C'e := by
        symm
        exact himageC'
      _ = e '' (Ce ∩ closure C'e) := hEqE'
      _ = C ∩ closure C' := himageInter
  exact hEqE''

/-- If the relative interior of a coordinate subset `D` of `C` meets a face `C'` of `C`,
then `D` is contained in `C'`. -/
lemma subset_of_isFace_of_convex_of_euclideanRelativeInterior_fin_inter {n : ℕ}
    {C C' D : Set (Fin n → ℝ)} (hC' : IsFace (𝕜 := ℝ) C C') (hDC : D ⊆ C)
    (hri : (euclideanRelativeInterior_fin n D ∩ C').Nonempty) :
    D ⊆ C' := by
  classical
  let e := (EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ))
  have hC'e_face : IsFace (𝕜 := ℝ) (e.symm '' C) (e.symm '' C') :=
    isFace_image_equiv_fin (n := n) (C := C) (C' := C') hC'
  have hDC' : e.symm '' D ⊆ e.symm '' C := by
    intro x hx
    rcases hx with ⟨x', hx', rfl⟩
    exact ⟨x', hDC hx', rfl⟩
  have hri' : (euclideanRelativeInterior n (e.symm '' D) ∩ e.symm '' C').Nonempty := by
    rcases hri with ⟨z, hz⟩
    rcases hz with ⟨hzri, hzC'⟩
    have hzri' :
        e.symm z ∈ euclideanRelativeInterior n (e.symm '' D) :=
      (mem_euclideanRelativeInterior_fin_iff (n := n) (C := D) (x := z)).1 hzri
    have hzC'' : e.symm z ∈ e.symm '' C' := ⟨z, hzC', rfl⟩
    exact ⟨e.symm z, ⟨hzri', hzC''⟩⟩
  have hsubsetE :
      e.symm '' D ⊆ e.symm '' C' :=
    subset_of_isFace_of_convex_of_euclideanRelativeInterior_inter (n := n)
      (C := e.symm '' C) (C' := e.symm '' C') (D := e.symm '' D) hC'e_face hDC' hri'
  intro x hxD
  have hxE : e.symm x ∈ e.symm '' D := ⟨x, hxD, rfl⟩
  have hxE' : e.symm x ∈ e.symm '' C' := hsubsetE hxE
  rcases hxE' with ⟨y, hyC', hyEq⟩
  have hyEq' : y = x := by
    apply e.symm.injective
    simpa [eq_comm] using hyEq
  simpa [hyEq'] using hyC'

/-- The coordinate equivalence sends a Euclidean face to a face of the image of its ambient set. -/
lemma isFace_image_equiv_fin_symm {n : ℕ} {C C' : Set (EuclideanSpace ℝ (Fin n))}
    (hC' : IsFace (𝕜 := ℝ) C C') :
    IsFace (𝕜 := ℝ) ((EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)) '' C) ((EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ)) '' C') := by
  let e := (EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ))
  exact ⟨Convex.affine_image (f := e.toAffineMap) hC'.1,
    hC'.2.image_affineMap e.toAffineMap e.injective⟩

/-- A convex face of a closed coordinate set is closed. -/
lemma isClosed_of_isFace_fin {n : ℕ} {C C' : Set (Fin n → ℝ)} (hC' : IsFace (𝕜 := ℝ) C C')
    (hC'conv : Convex ℝ C') (hCclosed : IsClosed C) : IsClosed C' := by
  rw [isFace_eq_inter_closure_fin hC' hC'conv]
  exact hCclosed.inter isClosed_closure

/-- A relative boundary point of a closed convex coordinate set lies in the relative
interior of a proper nonempty convex face. -/
lemma exists_proper_face_with_mem_ri_of_mem_euclideanRelativeBoundary {n : ℕ}
    {C : Set (Fin n → ℝ)} (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    {x : Fin n → ℝ} (hx : x ∈ euclideanRelativeBoundary_fin n C) :
    ∃ F : Set (Fin n → ℝ),
      IsFace (𝕜 := ℝ) C F ∧ F ≠ C ∧ F.Nonempty ∧ Convex ℝ F ∧
        x ∈ euclideanRelativeInterior_fin n F := by
  rw [euclideanRelativeBoundary_fin_eq_diff_of_isClosed hCclosed] at hx
  let e := (EuclideanSpace.equiv (ι := Fin n) (𝕜 := ℝ))
  have hxE : e.symm x ∈ e.symm '' C := ⟨x, hx.1, rfl⟩
  have hconvE : Convex ℝ (e.symm '' C) :=
    Convex.affine_image (f := e.symm.toAffineMap) hCconv
  have hxU : e.symm x ∈ ⋃₀ faceRelativeInteriors n (e.symm '' C) := by
    rw [faceRelativeInteriors_sUnion_eq ⟨_, hxE⟩ hconvE]
    exact hxE
  obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp hxU
  obtain ⟨F, hFface, hFne, hFconv, rfl⟩ := mem_faceRelativeInteriors_iff.mp hU
  have himage : e '' (e.symm '' C) = C := e.toEquiv.image_symm_image C
  have hpreimage : e.symm '' (e '' F) = F := e.symm.toEquiv.image_symm_image F
  have hface : IsFace (𝕜 := ℝ) C (e '' F) :=
    himage ▸ isFace_image_equiv_fin_symm hFface
  have hri : x ∈ euclideanRelativeInterior_fin n (e '' F) := by
    apply mem_euclideanRelativeInterior_fin_iff.mpr
    change e.symm x ∈ euclideanRelativeInterior n (e.symm '' (e '' F))
    rwa [hpreimage]
  refine ⟨e '' F, hface, ?_, hFne.image e, Convex.affine_image (f := e.toAffineMap) hFconv, hri⟩
  intro hEq
  exact hx.2 (hEq ▸ hri)
