/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedImmersion
import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KernelIdeal
import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Presentation
import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent
import ReasLib.AlgebraicGeometry.LocallyRingedSpace.ClosedImmersion.Affine
import ReasLib.AlgebraicGeometry.Scheme.Immersion
import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite.Basic
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite presentation of closed immersions

A closed immersion is locally of finite presentation exactly when its kernel ideal sheaf is of
finite type.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

private lemma denseOver {T : Type u} [TopologicalSpace T]
    (U : TopologicalSpace.Opens T) :
    U.overEquivalence.functor.IsDenseSubsite
      ((Opens.grothendieckTopology T).over U)
      (Opens.grothendieckTopology U) := by
  infer_instance

private lemma continuousOver {T : Type u} [TopologicalSpace T]
    (U : TopologicalSpace.Opens T) :
    U.overEquivalence.functor.IsContinuous
      ((Opens.grothendieckTopology T).over U)
      (Opens.grothendieckTopology U) := by
  letI := denseOver U
  infer_instance

private lemma representablyFlatOver {T : Type u} [TopologicalSpace T]
    (U : TopologicalSpace.Opens T) :
    RepresentablyFlat U.overEquivalence.functor := by
  infer_instance

private lemma typePullbackEquivalenceOver {T : Type u} [TopologicalSpace T]
    (U : TopologicalSpace.Opens T) :
    (U.overEquivalence.functor.sheafPullback (Type u)
      ((Opens.grothendieckTopology T).over U)
      (Opens.grothendieckTopology U)).IsEquivalence := by
  letI := denseOver U
  letI := continuousOver U
  letI : (U.overEquivalence.functor.sheafPushforwardContinuous (Type u)
      ((Opens.grothendieckTopology T).over U)
      (Opens.grothendieckTopology U)).IsEquivalence := inferInstance
  exact (U.overEquivalence.functor.sheafAdjunctionContinuous (Type u)
    ((Opens.grothendieckTopology T).over U)
    (Opens.grothendieckTopology U)).isEquivalence_left_of_isEquivalence_right

private lemma structureMapIsoOver {T : Type u} [TopologicalSpace T]
    (U : TopologicalSpace.Opens T)
    (R : Sheaf (Opens.grothendieckTopology T) CommRingCat.{u}) :
    IsIso ((sheafCompose ((Opens.grothendieckTopology T).over U)
      (forget₂ CommRingCat RingCat)).map
        (show ((Opens.grothendieckTopology T).overPullback CommRingCat U).obj R ⟶
            (TopologicalSpace.Opens.sheafRestrict
                (X := TopCat.of T) (C := CommRingCat) U ⋙
              (TopologicalSpace.Opens.sheafEquivOver
                (X := TopCat.of T) (A := CommRingCat) U).inverse).obj R from
          ((TopologicalSpace.Opens.sheafRestrictSheafEquivOver
            (X := TopCat.of T) (A := CommRingCat) U).app R).inv)) := by
  letI : IsIso ((TopologicalSpace.Opens.sheafRestrictSheafEquivOver
      (X := TopCat.of T) (A := CommRingCat) U).app R).inv := inferInstance
  infer_instance

private lemma fromSpec_ΓIsoTop {X : Scheme.{u}} (U : X.affineOpens) :
    let g := U.2.fromSpec
    letI : IsOpenImmersion g := U.2.isOpenImmersion_fromSpec
    let hImage : g ''ᵁ (⊤ : (Spec Γ(X, U)).Opens) = U.1 :=
      g.image_top_eq_opensRange.trans U.2.opensRange_fromSpec
    (g.appIso ⊤).symm ≪≫ X.presheaf.mapIso (eqToIso hImage).symm.op =
      Scheme.ΓSpecIso Γ(X, U) := by
  dsimp only
  let g := U.2.fromSpec
  letI : IsOpenImmersion g := U.2.isOpenImmersion_fromSpec
  let hImage : g ''ᵁ (⊤ : (Spec Γ(X, U)).Opens) = U.1 :=
    g.image_top_eq_opensRange.trans U.2.opensRange_fromSpec
  apply Iso.ext
  rw [← cancel_mono (Scheme.ΓSpecIso Γ(X, U)).inv]
  simp only [Iso.trans_hom, Category.assoc, Iso.hom_inv_id]
  let q := (Spec Γ(X, U)).presheaf.map
    (eqToHom U.2.fromSpec_preimage_self).op
  rw [← cancel_mono q, Category.id_comp]
  simp only [Category.assoc]
  rw [← U.2.fromSpec_app_self]
  simp only [Iso.symm_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.inv]
  change (g.appIso ⊤).inv ≫ X.presheaf.map (eqToHom hImage.symm).op ≫
    g.app U.1 = q
  rw [g.naturality]
  rw [Scheme.Hom.appIso_inv_app_assoc]
  rw [← Functor.map_comp]
  rfl

private noncomputable def chartSectionsIso {X : Scheme.{u}} (M : X.Modules)
    (U : X.affineOpens) :
    letI : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
    (moduleSpecΓFunctor (R := Γ(X, U))).obj
        ((Scheme.Modules.restrictFunctor U.2.fromSpec).obj M) ≅
      ModuleCat.of Γ(X, U) Γ(M, U.1) := by
  let g := U.2.fromSpec
  letI : IsOpenImmersion g := U.2.isOpenImmersion_fromSpec
  let hImage : g ''ᵁ (⊤ : (Spec Γ(X, U)).Opens) = U.1 :=
    g.image_top_eq_opensRange.trans U.2.opensRange_fromSpec
  let eAdd :
      (forget₂ (ModuleCat Γ(X, U)) AddCommGrpCat).obj
          ((moduleSpecΓFunctor (R := Γ(X, U))).obj
            ((Scheme.Modules.restrictFunctor g).obj M)) ≅
        (forget₂ (ModuleCat Γ(X, U)) AddCommGrpCat).obj
          (ModuleCat.of Γ(X, U) Γ(M, U.1)) :=
    M.restrictAppIso g ⊤ ≪≫
      M.presheaf.mapIso (eqToIso hImage).symm.op
  exact ModuleCat.isoMk eAdd (by
    intro r
    ext x
    let N := (Scheme.Modules.restrictFunctor g).obj M
    let xN : Γ(N, (⊤ : (Spec Γ(X, U)).Opens)) := x
    change r • (M.presheaf.map (eqToHom hImage.symm).op
      ((M.restrictAppIso g ⊤).hom xN)) =
      M.presheaf.map (eqToHom hImage.symm).op
        ((M.restrictAppIso g ⊤).hom
          (((Scheme.ΓSpecIso Γ(X, U)).inv.hom r) • xN))
    rw [Scheme.Modules.smul_restrictAppIso_hom_apply]
    rw [M.map_smul]
    have hRing := congrArg Iso.hom (fromSpec_ΓIsoTop U)
    have hr := congrArg
      (fun f => f.hom ((Scheme.ΓSpecIso Γ(X, U)).inv.hom r)) hRing
    simp only [Iso.trans_hom, CommRingCat.hom_comp,
      Iso.inv_hom_id_apply] at hr
    exact congrArg
      (fun s : Γ(X, U) => s •
        (M.presheaf.map (eqToHom hImage.symm).op
          ((M.restrictAppIso g ⊤).hom xN))) hr.symm)

private noncomputable def chartIdealSectionsIso {X Z : Scheme.{u}}
    (i : Z ⟶ X) (U : X.affineOpens) :
    letI : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
    (moduleSpecΓFunctor (R := Γ(X, U))).obj
        ((Scheme.Modules.restrictFunctor U.2.fromSpec).obj
          (RingedSpace.Hom.idealSheaf i.toShHom)) ≅
      ModuleCat.of Γ(X, U)
        (LocallyRingedSpace.Hom.affineOpenKernelIdeal i.toLRSHom U) :=
  chartSectionsIso (RingedSpace.Hom.idealSheaf i.toShHom) U ≪≫
    SheafOfModules.RingedSite.KernelIdeal.sectionsIso
      (RingedSpace.Hom.commRingSheafPushforwardMap i.toShHom) (op U.1)

private lemma quotient_lfp_iff_fg {R : Type u} [CommRing R] (I : Ideal R) :
    LocallyOfFinitePresentation
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) ↔ I.FG := by
  rw [LocallyOfFinitePresentation.SpecMap_iff]
  constructor
  · intro h
    letI : Algebra.FinitePresentation R (R ⧸ I) := h
    simpa [Ideal.Quotient.mkₐ_ker] using
      (Algebra.FinitePresentation.ker_fG_of_surjective
        (Ideal.Quotient.mkₐ R I) (Ideal.Quotient.mkₐ_surjective R I))
  · intro h
    exact RingHom.FinitePresentation.of_surjective
      (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective (by simpa using h)

private lemma lfp_iff_forall_affine {X Z : Scheme.{u}} (i : Z ⟶ X) :
    LocallyOfFinitePresentation i ↔
      ∀ U : X.affineOpens, LocallyOfFinitePresentation (i ∣_ U) := by
  letI : IsZariskiLocalAtTarget @LocallyOfFinitePresentation.{u} :=
    @HasRingHomProperty.instIsZariskiLocalAtTarget
      (@LocallyOfFinitePresentation.{u}) (@RingHom.FinitePresentation)
      instHasRingHomPropertyLocallyOfFinitePresentationFinitePresentation
  exact IsZariskiLocalAtTarget.iff_of_iSup_eq_top
    (P := @LocallyOfFinitePresentation.{u}) (f := i)
    (fun U : X.affineOpens ↦ U.1) (iSup_affineOpens_eq_top X)

end AlgebraicGeometry
