/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Weiran Shi, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Conjugate.DomainSupport
public import ReasLib.Analysis.Convex.HyperplaneSeparation
public import ReasLib.Analysis.AffineSpace.Hyperplane
public import ReasLib.Analysis.Convex.IntrinsicInterior.Euclidean

/-!
# Separation and relative-interior feasibility for convex domains

A subspace is properly separated from the effective domain of a proper convex
function exactly when an orthogonal direction has nonpositive conjugate
recession and its opposite has strictly positive conjugate recession.
For the range of a linear map, such directions lie in the kernel of its
adjoint. The absence of these directions is equivalent to the range meeting
the relative interior of the effective domain.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 16.
-/

public section

namespace ERealConvex

open scoped Matrix Pointwise

/-- The infimum of a coordinate projection is negative exactly when the support
in the opposite direction is positive. -/
private lemma sInf_dotProduct_neg_iff {n : Nat} (C : Set (Fin n → ℝ))
    (b : Fin n → ℝ) :
    (0 : EReal) > sInf ((fun x : Fin n → ℝ => ((x ⬝ᵥ b : ℝ) : EReal)) '' C) ↔
      sSup ((fun x : Fin n → ℝ => ((x ⬝ᵥ (-b) : ℝ) : EReal)) '' C) > (0 : EReal) := by
  rw [SupportFunction.sInf_dotProduct_eq_neg_coordinate, ← SupportFunction.coordinate_apply]
  simpa only [neg_zero] using
    (EReal.neg_lt_neg_iff (a := SupportFunction.coordinate C (-b)) (b := 0))

/-- A submodule and the effective domain of a proper convex function are properly
separated exactly when an orthogonal direction has conjugate recession at most zero
and its opposite has conjugate recession strictly positive. -/
lemma properSeparation_submodule_domain_iff
    {n : Nat} (L : Submodule ℝ (Fin n → ℝ)) (f : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f) :
    (∃ H, HyperplaneSeparatesProperly n H (L : Set (Fin n → ℝ))
          (effectiveDomain (Set.univ : Set (Fin n → ℝ)) f)) ↔
      ∃ xStar : Fin n → ℝ,
        xStar ∈ orthogonalComplement n L ∧
          recessionFunctionEReal (fenchelConjugate f) xStar ≤ (0 : EReal) ∧
            recessionFunctionEReal (fenchelConjugate f) (-xStar) > (0 : EReal) := by
  classical
  set domf : Set (Fin n → ℝ) := effectiveDomain (Set.univ : Set (Fin n → ℝ)) f
  have hLne : (L : Set (Fin n → ℝ)).Nonempty := by
    refine ⟨0, by simp⟩
  have hdomne : domf.Nonempty :=
    properConvexFunctionOn_effectiveDomain_nonempty hf
  have hsep_iff :
      (∃ H, HyperplaneSeparatesProperly n H (L : Set (Fin n → ℝ)) domf) ↔
        ∃ b : Fin n → ℝ,
          sInf ((fun x : Fin n → ℝ => ((x ⬝ᵥ b : ℝ) : EReal)) '' (L : Set (Fin n → ℝ))) ≥
              sSup ((fun x : Fin n → ℝ => ((x ⬝ᵥ b : ℝ) : EReal)) '' domf) ∧
            sSup ((fun x : Fin n → ℝ => ((x ⬝ᵥ b : ℝ) : EReal)) '' (L : Set (Fin n → ℝ))) >
              sInf ((fun x : Fin n → ℝ => ((x ⬝ᵥ b : ℝ) : EReal)) '' domf) := by
    simpa [domf] using
      (exists_hyperplaneSeparatesProperly_iff (n := n) (C₁ := (L : Set (Fin n → ℝ)))
        (C₂ := domf) hLne hdomne)
  have hsupp :
      SupportFunction.coordinate domf = recessionFunctionEReal (fenchelConjugate f) := by
    simpa only [domf, effectiveDomain_univ_eq_effective_domain] using
      support_domain_eq_recession_conjugate f hf
  have hsSup_dom (b : Fin n → ℝ) :
      sSup ((fun x : Fin n → ℝ => ((x ⬝ᵥ b : ℝ) : EReal)) '' domf) =
        SupportFunction.coordinate domf b :=
    (SupportFunction.coordinate_apply domf b).symm
  have hSup_dom_neg (b : Fin n → ℝ) :
      sSup ((fun x : Fin n → ℝ => ((x ⬝ᵥ (-b) : ℝ) : EReal)) '' domf) =
        SupportFunction.coordinate domf (-b) := by
    simpa using hsSup_dom (-b)
  constructor
  · intro hsep
    rcases (hsep_iff).1 hsep with ⟨b, hInfSup, hSupInf⟩
    have hL := SupportFunction.sInf_sSup_dotProduct_submodule (L := L) (b := b)
    rcases hL with ⟨hInfL, hSupL⟩
    have hb : b ∈ orthogonalComplement n L := by
      by_contra hb
      have hInfL' :
          sInf ((fun x : Fin n → ℝ => ((x ⬝ᵥ b : ℝ) : EReal)) '' (L : Set (Fin n → ℝ))) =
            (⊥ : EReal) := by
        simpa [hb] using hInfL
      have hSup_dom_pos : (⊥ : EReal) < sSup ((fun x : Fin n → ℝ => ((x ⬝ᵥ b : ℝ) : EReal)) '' domf) := by
        rcases hdomne with ⟨x, hx⟩
        have hxmem :
            ((x ⬝ᵥ b : ℝ) : EReal) ∈
              ((fun x : Fin n → ℝ => ((x ⬝ᵥ b : ℝ) : EReal)) '' domf) :=
          ⟨x, hx, rfl⟩
        have hle : ((x ⬝ᵥ b : ℝ) : EReal) ≤
            sSup ((fun x : Fin n → ℝ => ((x ⬝ᵥ b : ℝ) : EReal)) '' domf) := le_sSup hxmem
        exact lt_of_lt_of_le (EReal.bot_lt_coe (x ⬝ᵥ b)) hle
      have hInfSup' :
          (⊥ : EReal) ≥ sSup ((fun x : Fin n → ℝ => ((x ⬝ᵥ b : ℝ) : EReal)) '' domf) := by
        simpa [hInfL'] using hInfSup
      exact (not_le_of_gt hSup_dom_pos) hInfSup'
    have hInfL' :
        sInf ((fun x : Fin n → ℝ => ((x ⬝ᵥ b : ℝ) : EReal)) '' (L : Set (Fin n → ℝ))) =
          (0 : EReal) := by
      simpa [hb] using hInfL
    have hSupL' :
        sSup ((fun x : Fin n → ℝ => ((x ⬝ᵥ b : ℝ) : EReal)) '' (L : Set (Fin n → ℝ))) =
          (0 : EReal) := by
      simpa [hb] using hSupL
    have hSup_dom_le :
        sSup ((fun x : Fin n → ℝ => ((x ⬝ᵥ b : ℝ) : EReal)) '' domf) ≤ (0 : EReal) := by
      have hInfSup' : (0 : EReal) ≥
          sSup ((fun x : Fin n → ℝ => ((x ⬝ᵥ b : ℝ) : EReal)) '' domf) := by
        simpa [hInfL'] using hInfSup
      exact hInfSup'
    have hInf_dom_lt :
        (0 : EReal) >
          sInf ((fun x : Fin n → ℝ => ((x ⬝ᵥ b : ℝ) : EReal)) '' domf) := by
      simpa [hSupL'] using hSupInf
    have hSup_dom_neg_pos :
        sSup ((fun x : Fin n → ℝ => ((x ⬝ᵥ (-b) : ℝ) : EReal)) '' domf) > (0 : EReal) :=
      (sInf_dotProduct_neg_iff (C := domf) (b := b)).1 hInf_dom_lt
    refine ⟨b, hb, ?_, ?_⟩
    · have hle :
        SupportFunction.coordinate domf b ≤ (0 : EReal) := by
          simpa [hsSup_dom b] using hSup_dom_le
      simpa [hsupp] using hle
    · have hpos :
        SupportFunction.coordinate domf (-b) > (0 : EReal) := by
          rw [← hSup_dom_neg b]
          exact hSup_dom_neg_pos
      simpa [hsupp] using hpos
  · rintro ⟨xStar, hxorth, hle, hpos⟩
    have hL := SupportFunction.sInf_sSup_dotProduct_submodule (L := L) (b := xStar)
    rcases hL with ⟨hInfL, hSupL⟩
    have hInfL' :
        sInf ((fun x : Fin n → ℝ => ((x ⬝ᵥ xStar : ℝ) : EReal)) '' (L : Set (Fin n → ℝ))) =
          (0 : EReal) := by
      simpa [hxorth] using hInfL
    have hSupL' :
        sSup ((fun x : Fin n → ℝ => ((x ⬝ᵥ xStar : ℝ) : EReal)) '' (L : Set (Fin n → ℝ))) =
          (0 : EReal) := by
      simpa [hxorth] using hSupL
    have hSup_dom_le :
        sSup ((fun x : Fin n → ℝ => ((x ⬝ᵥ xStar : ℝ) : EReal)) '' domf) ≤ (0 : EReal) := by
      have hle' :
          SupportFunction.coordinate domf xStar ≤ (0 : EReal) := by
        simpa [hsupp] using hle
      simpa [hsSup_dom xStar] using hle'
    have hSup_dom_neg_pos :
        sSup ((fun x : Fin n → ℝ => ((x ⬝ᵥ (-xStar) : ℝ) : EReal)) '' domf) > (0 : EReal) := by
      have hpos' :
          SupportFunction.coordinate domf (-xStar) > (0 : EReal) := by
        simpa [hsupp] using hpos
      rw [hSup_dom_neg xStar]
      exact hpos'
    have hInf_dom_lt :
        (0 : EReal) >
          sInf ((fun x : Fin n → ℝ => ((x ⬝ᵥ xStar : ℝ) : EReal)) '' domf) :=
      (sInf_dotProduct_neg_iff (C := domf) (b := xStar)).2 hSup_dom_neg_pos
    have hInfSup :
        sInf ((fun x : Fin n → ℝ => ((x ⬝ᵥ xStar : ℝ) : EReal)) '' (L : Set (Fin n → ℝ))) ≥
          sSup ((fun x : Fin n → ℝ => ((x ⬝ᵥ xStar : ℝ) : EReal)) '' domf) := by
      simpa [hInfL'] using hSup_dom_le
    have hSupInf :
        sSup ((fun x : Fin n → ℝ => ((x ⬝ᵥ xStar : ℝ) : EReal)) '' (L : Set (Fin n → ℝ))) >
          sInf ((fun x : Fin n → ℝ => ((x ⬝ᵥ xStar : ℝ) : EReal)) '' domf) := by
      simpa [hSupL'] using hInf_dom_lt
    exact (hsep_iff).2 ⟨xStar, hInfSup, hSupInf⟩

/-- A submodule meets the relative interior of the effective domain of a proper convex
function exactly when no orthogonal direction has conjugate recession at most zero
and conjugate recession strictly positive in the opposite direction. -/
lemma submodule_meets_ri_domain_iff
    {n : Nat} (L : Submodule ℝ (Fin n → ℝ)) (f : (Fin n → ℝ) → EReal)
    (hf : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f) :
    Set.Nonempty
        ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹' (L : Set (Fin n → ℝ)) ∩
          euclideanRelativeInterior n
            ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin n → ℝ)) f)) ↔
      ¬ ∃ xStar : Fin n → ℝ,
          xStar ∈ orthogonalComplement n L ∧
            recessionFunctionEReal (fenchelConjugate f) xStar ≤ (0 : EReal) ∧
              recessionFunctionEReal (fenchelConjugate f) (-xStar) > (0 : EReal) := by
  classical
  set domf : Set (Fin n → ℝ) := effectiveDomain (Set.univ : Set (Fin n → ℝ)) f
  have hLne : (L : Set (Fin n → ℝ)).Nonempty := by
    refine ⟨0, by simp⟩
  have hdomne : domf.Nonempty :=
    properConvexFunctionOn_effectiveDomain_nonempty hf
  have hLconv : Convex ℝ (L : Set (Fin n → ℝ)) := L.convex
  have hdomconv : Convex ℝ domf :=
    effectiveDomain_convex (S := (Set.univ : Set (Fin n → ℝ))) (f := f) hf.1
  have hnonempty_iff :
      Set.Nonempty
          (((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹' (L : Set (Fin n → ℝ))) ∩
            euclideanRelativeInterior n
              ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹' domf)) ↔
        ¬ Disjoint (intrinsicInterior ℝ (L : Set (Fin n → ℝ))) (intrinsicInterior ℝ domf) := by
    simpa [domf] using
      (coordinateSubmodule_meets_ri_iff
        (L := L) (C := domf))
  have hsep_iff :
      (∃ H, HyperplaneSeparatesProperly n H (L : Set (Fin n → ℝ)) domf) ↔
        Disjoint (intrinsicInterior ℝ (L : Set (Fin n → ℝ))) (intrinsicInterior ℝ domf) := by
    simpa [domf] using
      (exists_hyperplaneSeparatesProperly_iff_disjoint_intrinsicInterior (n := n)
        (C₁ := (L : Set (Fin n → ℝ))) (C₂ := domf) hLne hdomne hLconv hdomconv)
  have hsep_iff' :
      ¬ Disjoint (intrinsicInterior ℝ (L : Set (Fin n → ℝ))) (intrinsicInterior ℝ domf) ↔
        ¬ ∃ H, HyperplaneSeparatesProperly n H (L : Set (Fin n → ℝ)) domf := by
    exact (not_congr hsep_iff).symm
  have horth_iff :
      (∃ H, HyperplaneSeparatesProperly n H (L : Set (Fin n → ℝ)) domf) ↔
        ∃ xStar : Fin n → ℝ,
          xStar ∈ orthogonalComplement n L ∧
            recessionFunctionEReal (fenchelConjugate f) xStar ≤ (0 : EReal) ∧
              recessionFunctionEReal (fenchelConjugate f) (-xStar) > (0 : EReal) := by
    simpa [domf] using
      (properSeparation_submodule_domain_iff
        (L := L) (f := f) hf)
  calc
    Set.Nonempty
        (((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹' (L : Set (Fin n → ℝ))) ∩
          euclideanRelativeInterior n
            ((fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) ⁻¹' domf)) ↔
        ¬ Disjoint (intrinsicInterior ℝ (L : Set (Fin n → ℝ))) (intrinsicInterior ℝ domf) := hnonempty_iff
    _ ↔ ¬ ∃ H, HyperplaneSeparatesProperly n H (L : Set (Fin n → ℝ)) domf := hsep_iff'
    _ ↔
        ¬ ∃ xStar : Fin n → ℝ,
          xStar ∈ orthogonalComplement n L ∧
            recessionFunctionEReal (fenchelConjugate f) xStar ≤ (0 : EReal) ∧
              recessionFunctionEReal (fenchelConjugate f) (-xStar) > (0 : EReal) := by
      simpa using (not_congr horth_iff)

/-- The coordinate range meets the relative interior of the effective domain exactly when
some input is mapped into that relative interior. -/
lemma coordRange_meets_ri_domain_iff {n m : Nat}
    (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) (g : (Fin m → ℝ) → EReal) :
    Set.Nonempty
        (((fun z : EuclideanSpace ℝ (Fin m) => (z : Fin m → ℝ)) ⁻¹'
              (LinearMap.range (EuclideanSpace.coordLinearMap A) : Set (Fin m → ℝ))) ∩
          euclideanRelativeInterior m
            ((fun z : EuclideanSpace ℝ (Fin m) => (z : Fin m → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin m → ℝ)) g)) ↔
      ∃ x : EuclideanSpace ℝ (Fin n),
        A x ∈
          euclideanRelativeInterior m
            ((fun z : EuclideanSpace ℝ (Fin m) => (z : Fin m → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin m → ℝ)) g) := by
  constructor
  · rintro ⟨z, hz⟩
    have hzA :
        (z : Fin m → ℝ) ∈ (LinearMap.range (EuclideanSpace.coordLinearMap A) : Set (Fin m → ℝ)) :=
      (Set.mem_preimage).1 hz.1
    rcases (LinearMap.mem_range).1 hzA with ⟨x, hx⟩
    have hx' : A x = z := by
      exact congrArg (WithLp.toLp 2) hx
    refine ⟨x, ?_⟩
    simpa [hx'] using hz.2
  · rintro ⟨x, hx⟩
    refine ⟨A x, ?_⟩
    constructor
    · refine (Set.mem_preimage).2 ?_
      exact (LinearMap.mem_range).2 ⟨x, rfl⟩
    · exact hx

/-- An orthogonal direction to the coordinate range satisfying the two directed conjugate
recession bounds exists exactly when a vector in the kernel of the adjoint satisfies
the same bounds in coordinates. -/
lemma exists_coordRange_recession_iff_adjoint
    {n m : Nat} (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (g : (Fin m → ℝ) → EReal) :
    (∃ xStar : Fin m → ℝ,
        xStar ∈ orthogonalComplement m (LinearMap.range (EuclideanSpace.coordLinearMap A)) ∧
          recessionFunctionEReal (fenchelConjugate g) xStar ≤ (0 : EReal) ∧
            recessionFunctionEReal (fenchelConjugate g) (-xStar) > (0 : EReal)) ↔
      ∃ yStar : EuclideanSpace ℝ (Fin m),
        ((LinearMap.adjoint :
                (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) ≃ₗ⋆[ℝ]
                  (EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
              A)
            yStar = 0 ∧
          recessionFunctionEReal (fenchelConjugate g) (yStar : Fin m → ℝ) ≤ (0 : EReal) ∧
            recessionFunctionEReal (fenchelConjugate g) (-yStar : Fin m → ℝ) > (0 : EReal) := by
  constructor
  · rintro ⟨xStar, hxorth, hle, hgt⟩
    refine ⟨WithLp.toLp 2 xStar, ?_⟩
    have hAdj :
        ((LinearMap.adjoint :
                (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) ≃ₗ⋆[ℝ]
                  (EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
              A)
            (WithLp.toLp 2 xStar) = 0 := by
      refine
        (EuclideanSpace.mem_coordRange_orthogonal_iff
              (A := A) (yStar := WithLp.toLp 2 xStar)).1 ?_
      exact hxorth
    refine ⟨hAdj, ?_, ?_⟩
    · simpa using hle
    · simpa using hgt
  · rintro ⟨yStar, hAdj, hle, hgt⟩
    refine ⟨(yStar : Fin m → ℝ), ?_⟩
    have hxorth :
        (yStar : Fin m → ℝ) ∈
          orthogonalComplement m (LinearMap.range (EuclideanSpace.coordLinearMap A)) :=
      (EuclideanSpace.mem_coordRange_orthogonal_iff (A := A) (yStar := yStar)).2
        hAdj
    exact ⟨hxorth, hle, hgt⟩

/-- The image of a Euclidean linear map meets the relative interior of the effective domain
of a proper convex function exactly when no direction in the kernel of the adjoint has
conjugate recession at most zero and strictly positive conjugate recession in the
opposite direction. -/
theorem no_adjoint_recession_obstruction_iff
    {n m : Nat} (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (g : (Fin m → ℝ) → EReal)
    (hg : ProperConvexFunctionOn (Set.univ : Set (Fin m → ℝ)) g) :
    (¬ ∃ yStar : EuclideanSpace ℝ (Fin m),
        ((LinearMap.adjoint :
                (EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) ≃ₗ⋆[ℝ]
                  (EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)))
              A)
            yStar = 0 ∧
          recessionFunctionEReal (fenchelConjugate g) (yStar : Fin m → ℝ) ≤ (0 : EReal) ∧
            recessionFunctionEReal (fenchelConjugate g) (-yStar : Fin m → ℝ) > (0 : EReal)) ↔
      ∃ x : EuclideanSpace ℝ (Fin n),
        A x ∈
          euclideanRelativeInterior m
            ((fun z : EuclideanSpace ℝ (Fin m) => (z : Fin m → ℝ)) ⁻¹'
              effectiveDomain (Set.univ : Set (Fin m → ℝ)) g) := by
  exact (not_congr (exists_coordRange_recession_iff_adjoint A g)).symm.trans <|
    (submodule_meets_ri_domain_iff (LinearMap.range (EuclideanSpace.coordLinearMap A)) g hg).symm.trans <|
      coordRange_meets_ri_domain_iff A g

end ERealConvex
