/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Degree.GradedPullback

/-!
# Base change for degreewise relative projective-spectrum functors

This leaf turns explicit graded pullback and pointwise comparison data into a
natural isomorphism of functors on test schemes.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {S S' : Scheme.{u}}
variable {𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf}
variable {d : ℕ}

/-- The explicit pointwise base-change type is canonically isomorphic to the
value of the categorical pullback functor. -/
noncomputable def relativeProjDegreeBaseChangeObjIsoPullback
    (g : S' ⟶ S) (F_d : RelativeProjDegreeFunctor S 𝒜 d) (T : Schemeᵒᵖ) :
    relativeProjDegreeBaseChangeObj g F_d T ≅
      (CategoryTheory.Limits.pullback (yoneda.map g) F_d.baseMap).obj T :=
  (CategoryTheory.Limits.pullbackObjIso (yoneda.map g) F_d.baseMap T ≪≫
    CategoryTheory.Limits.Types.pullbackIsoPullback
      ((yoneda.map g).app T) (F_d.baseMap.app T)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem baseChangeObjIsoPullback_hom_fst
    (g : S' ⟶ S) (F_d : RelativeProjDegreeFunctor S 𝒜 d) (T : Schemeᵒᵖ) :
    (relativeProjDegreeBaseChangeObjIsoPullback g F_d T).hom ≫
        (Limits.pullback.fst (yoneda.map g) F_d.baseMap).app T =
      TypeCat.ofHom (fun x : relativeProjDegreeBaseChangeObj g F_d T ↦ x.1.1) := by
  simp only [relativeProjDegreeBaseChangeObjIsoPullback, Iso.symm_hom, Iso.trans_inv,
    Category.assoc, Limits.pullbackObjIso_inv_comp_fst]
  exact Limits.Types.pullbackIsoPullback_inv_fst ((yoneda.map g).app T) (F_d.baseMap.app T)

set_option backward.isDefEq.respectTransparency false in
private theorem baseChangeObjIsoPullback_hom_snd
    (g : S' ⟶ S) (F_d : RelativeProjDegreeFunctor S 𝒜 d) (T : Schemeᵒᵖ) :
    (relativeProjDegreeBaseChangeObjIsoPullback g F_d T).hom ≫
        (Limits.pullback.snd (yoneda.map g) F_d.baseMap).app T =
      TypeCat.ofHom (fun x : relativeProjDegreeBaseChangeObj g F_d T ↦ x.1.2) := by
  simp only [relativeProjDegreeBaseChangeObjIsoPullback, Iso.symm_hom, Iso.trans_inv,
    Category.assoc, Limits.pullbackObjIso_inv_comp_snd]
  exact Limits.Types.pullbackIsoPullback_inv_snd ((yoneda.map g).app T) (F_d.baseMap.app T)

namespace RelativeProjDegreeFunctorPullback

end RelativeProjDegreeFunctorPullback

end AlgebraicGeometry.Scheme
