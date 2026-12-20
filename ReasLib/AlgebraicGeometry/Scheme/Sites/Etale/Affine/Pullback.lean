/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback

/-!
# Affine étale pullback

This file constructs affine étale base change along affine morphisms and its
comparison with ordinary étale pullback.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.AffineEtale

variable {S T : Scheme.{u}}

/-- The affine étale object obtained by base change along an affine morphism. -/
noncomputable def pullbackObj (f : T ⟶ S) [IsAffineHom f] (U : S.AffineEtale) :
    T.AffineEtale :=
  let h_affine : IsAffine (CategoryTheory.Limits.pullback U.hom f) :=
    IsAffine.of_isPullback (IsPullback.of_hasPullback U.hom f)
  let h_iso : AlgebraicGeometry.Etale (@Scheme.isoSpec _ h_affine).inv :=
    inferInstance
  let h_snd : AlgebraicGeometry.Etale (CategoryTheory.Limits.pullback.snd U.hom f) :=
    letI : AlgebraicGeometry.Etale U.hom := U.prop
    inferInstance
  let h_map : AlgebraicGeometry.Etale
      ((@Scheme.isoSpec _ h_affine).inv ≫ CategoryTheory.Limits.pullback.snd U.hom f) :=
    @AlgebraicGeometry.Etale.etale_comp _ _ _ _ _ h_iso h_snd
  @AffineEtale.mk _ _
    ((@Scheme.isoSpec _ h_affine).inv ≫ CategoryTheory.Limits.pullback.snd U.hom f) h_map

/-- The morphism of spectra underlying affine étale base change. -/
noncomputable def pullbackMapScheme (f : T ⟶ S) [IsAffineHom f]
    {U V : S.AffineEtale} (g : U ⟶ V) :
    Spec Γ(CategoryTheory.Limits.pullback U.hom f, ⊤) ⟶
      Spec Γ(CategoryTheory.Limits.pullback V.hom f, ⊤) :=
  let hU : IsAffine (CategoryTheory.Limits.pullback U.hom f) :=
    IsAffine.of_isPullback (IsPullback.of_hasPullback U.hom f)
  let hV : IsAffine (CategoryTheory.Limits.pullback V.hom f) :=
    IsAffine.of_isPullback (IsPullback.of_hasPullback V.hom f)
  (@Scheme.isoSpec _ hU).inv ≫
    CategoryTheory.Limits.pullback.map U.hom f V.hom f (Scheme.Spec.map g.left) (𝟙 T) (𝟙 S)
      ((Category.comp_id U.hom).trans g.w.symm)
      ((Category.comp_id f).trans (Category.id_comp f).symm) ≫
    (@Scheme.isoSpec _ hV).hom

end AlgebraicGeometry.Scheme.AffineEtale
