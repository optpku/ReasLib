/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Degree.BaseChange
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open SheafOfModules.RingedSite

universe u

/- Lemma 27.16.1: for a positive degree, the functor associated to the pulled-back graded
algebra is canonically isomorphic to the fiber product of the original functor with the
functor of points of the new base. -/

#check (CategoryTheory.Limits.pullback :
  ∀ {X Y Z : AlgebraicGeometry.Scheme.{u}ᵒᵖ ⥤ Type u}
    (f : X ⟶ Z) (g : Y ⟶ Z) [CategoryTheory.Limits.HasPullback f g],
    AlgebraicGeometry.Scheme.{u}ᵒᵖ ⥤ Type u)

#check (AlgebraicGeometry.Scheme.RelativeProjDegreeFunctor :
  ∀ (S : AlgebraicGeometry.Scheme.{u})
    (𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf)
    (d : ℕ), Type (u + 1))

#check (AlgebraicGeometry.Scheme.RelativeProjGradedPullback :
  ∀ {S S' : AlgebraicGeometry.Scheme.{u}} (g : S' ⟶ S)
    (𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf)
    (𝒜' : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S'.sheaf),
    Type u)

#check (AlgebraicGeometry.Scheme.RelativeProjDegreeFunctor.toFunctor :
  ∀ {S : AlgebraicGeometry.Scheme.{u}}
    {𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf}
    {d : ℕ} (F_d : AlgebraicGeometry.Scheme.RelativeProjDegreeFunctor S 𝒜 d),
    AlgebraicGeometry.Scheme.{u}ᵒᵖ ⥤ Type u)

#check (AlgebraicGeometry.Scheme.RelativeProjDegreeFunctor.baseMap :
  ∀ {S : AlgebraicGeometry.Scheme.{u}}
    {𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf}
    {d : ℕ} (F_d : AlgebraicGeometry.Scheme.RelativeProjDegreeFunctor S 𝒜 d),
    F_d.toFunctor ⟶ CategoryTheory.yoneda.obj S)

#check (AlgebraicGeometry.Scheme.RelativeProjDegreeFunctor.degree_pos :
  ∀ {S : AlgebraicGeometry.Scheme.{u}}
    {𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf}
    {d : ℕ} (F_d : AlgebraicGeometry.Scheme.RelativeProjDegreeFunctor S 𝒜 d),
    1 ≤ d)

#check (AlgebraicGeometry.Scheme.RelativeProjDegreeFunctor.algebra_isQuasicoherent :
  ∀ {S : AlgebraicGeometry.Scheme.{u}}
    {𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf}
    {d : ℕ} (F_d : AlgebraicGeometry.Scheme.RelativeProjDegreeFunctor S 𝒜 d)
    (n : ℤ), (𝒜 n).IsQuasicoherent)

#check (AlgebraicGeometry.Scheme.RelativeProjDegreeFunctor.ofFunctor :
  ∀ {S : AlgebraicGeometry.Scheme.{u}}
    {𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf}
    {d : ℕ} (toFunctor : AlgebraicGeometry.Scheme.{u}ᵒᵖ ⥤ Type u)
    (baseMap : toFunctor ⟶ CategoryTheory.yoneda.obj S)
    (degree_pos : 1 ≤ d)
    (algebra_isQuasicoherent : ∀ n : ℤ, (𝒜 n).IsQuasicoherent),
    AlgebraicGeometry.Scheme.RelativeProjDegreeFunctor S 𝒜 d)

#check (AlgebraicGeometry.Scheme.RelativeProjDegreeFunctor.pointOver :
  ∀ {S : AlgebraicGeometry.Scheme.{u}}
    {𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf}
    {d : ℕ} (F_d : AlgebraicGeometry.Scheme.RelativeProjDegreeFunctor S 𝒜 d)
    (T : AlgebraicGeometry.Scheme.{u}ᵒᵖ)
    (t : (CategoryTheory.yoneda.obj S).obj T), Type u)

#check (AlgebraicGeometry.Scheme.RelativeProjDegreeFunctor.objIso :
  ∀ {S : AlgebraicGeometry.Scheme.{u}}
    {𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf}
    {d : ℕ} (F_d : AlgebraicGeometry.Scheme.RelativeProjDegreeFunctor S 𝒜 d)
    (T : AlgebraicGeometry.Scheme.{u}ᵒᵖ),
    F_d.toFunctor.obj T ≃
      Σ t : (CategoryTheory.yoneda.obj S).obj T, F_d.pointOver T t)

#check (AlgebraicGeometry.Scheme.relativeProjDegreeBaseChangeObj :
  ∀ {S S' : AlgebraicGeometry.Scheme.{u}}
    {𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf}
    {d : ℕ} (g : S' ⟶ S)
    (F_d : AlgebraicGeometry.Scheme.RelativeProjDegreeFunctor S 𝒜 d)
    (T : AlgebraicGeometry.Scheme.{u}ᵒᵖ), Type u)

#check (AlgebraicGeometry.Scheme.relativeProjDegreeBaseChangePoint :
  ∀ {S S' : AlgebraicGeometry.Scheme.{u}}
    {𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf}
    {d : ℕ} (g : S' ⟶ S)
    (F_d : AlgebraicGeometry.Scheme.RelativeProjDegreeFunctor S 𝒜 d)
    (T : AlgebraicGeometry.Scheme.{u}), Type u)

#check (AlgebraicGeometry.Scheme.relativeProjDegreeFunctorBaseChangeIsoHomAppOfEquiv :
  ∀ {S S' : AlgebraicGeometry.Scheme.{u}}
    {𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf}
    {d : ℕ} (g : S' ⟶ S)
    (F_d : AlgebraicGeometry.Scheme.RelativeProjDegreeFunctor S 𝒜 d)
    (𝒜' : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S'.sheaf)
    (F'_d : AlgebraicGeometry.Scheme.RelativeProjDegreeFunctor S' 𝒜' d)
    (homEquiv : ∀ (T : AlgebraicGeometry.Scheme.{u}ᵒᵖ)
      (t : (CategoryTheory.yoneda.obj S').obj T),
      F'_d.pointOver T t ≃ F_d.pointOver T (t ≫ g))
    (T : AlgebraicGeometry.Scheme.{u}ᵒᵖ),
    F'_d.toFunctor.obj T →
      AlgebraicGeometry.Scheme.relativeProjDegreeBaseChangeObj g F_d T)

#check (AlgebraicGeometry.Scheme.pulledBackGradedAlgebraSection :
  ∀ {S S' : AlgebraicGeometry.Scheme.{u}} (g : S' ⟶ S)
    (𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf)
    (n : ℤ) (U : (S'.Opens)ᵒᵖ), ModuleCat (S'.presheaf.obj U))

#check (AlgebraicGeometry.Scheme.RelativeProjGradedPullback.ofDegreeIso :
  ∀ {S S' : AlgebraicGeometry.Scheme.{u}}
    {𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf}
    {g : S' ⟶ S}
    {𝒜' : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S'.sheaf}
    (degreeIso : ∀ n : ℤ,
      ((AlgebraicGeometry.Scheme.Modules.pullback g).obj (𝒜 n)) ≅ 𝒜' n)
    (pullbackOne : ∀ U : (S'.Opens)ᵒᵖ,
      AlgebraicGeometry.Scheme.pulledBackGradedAlgebraSection g 𝒜 0 U)
    (pullbackMul : ∀ (U : (S'.Opens)ᵒᵖ) (n m : ℤ),
      AlgebraicGeometry.Scheme.pulledBackGradedAlgebraSection g 𝒜 n U →ₗ[S'.presheaf.obj U]
        AlgebraicGeometry.Scheme.pulledBackGradedAlgebraSection g 𝒜 m U →ₗ[S'.presheaf.obj U]
          AlgebraicGeometry.Scheme.pulledBackGradedAlgebraSection g 𝒜 (n + m) U)
    (map_one : ∀ U : (S'.Opens)ᵒᵖ,
      (((degreeIso 0).hom.val.app U).hom) (pullbackOne U) = 𝒜'.one U)
    (map_mul : ∀ (U : (S'.Opens)ᵒᵖ) (n m : ℤ)
      (a : AlgebraicGeometry.Scheme.pulledBackGradedAlgebraSection g 𝒜 n U)
      (b : AlgebraicGeometry.Scheme.pulledBackGradedAlgebraSection g 𝒜 m U),
      (((degreeIso (n + m)).hom.val.app U).hom) (pullbackMul U n m a b) =
        𝒜'.mul U n m ((((degreeIso n).hom.val.app U).hom) a)
          ((((degreeIso m).hom.val.app U).hom) b)),
    AlgebraicGeometry.Scheme.RelativeProjGradedPullback g 𝒜 𝒜')

#check (AlgebraicGeometry.Scheme.RelativeProjGradedPullback.degreeMap :
  ∀ {S S' : AlgebraicGeometry.Scheme.{u}}
    {𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf}
    {g : S' ⟶ S}
    {𝒜' : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S'.sheaf}
    (pullback : AlgebraicGeometry.Scheme.RelativeProjGradedPullback g 𝒜 𝒜')
    (n : ℤ) (U : (S'.Opens)ᵒᵖ),
    AlgebraicGeometry.Scheme.pulledBackGradedAlgebraSection g 𝒜 n U →ₗ[S'.presheaf.obj U]
      (𝒜' n).val.obj U)

#check (AlgebraicGeometry.Scheme.relativeProjDegreeBaseChangeObjIsoPullback :
  ∀ {S S' : AlgebraicGeometry.Scheme.{u}}
    {𝒜 : SheafOfModules.RingedSite.GradedAlgebraSheaf.{u, u} S.sheaf}
    {d : ℕ} (g : S' ⟶ S)
    (F_d : AlgebraicGeometry.Scheme.RelativeProjDegreeFunctor S 𝒜 d)
    (T : AlgebraicGeometry.Scheme.{u}ᵒᵖ),
    AlgebraicGeometry.Scheme.relativeProjDegreeBaseChangeObj g F_d T ≅
      (CategoryTheory.Limits.pullback
        (CategoryTheory.yoneda.map g) F_d.baseMap).obj T)

