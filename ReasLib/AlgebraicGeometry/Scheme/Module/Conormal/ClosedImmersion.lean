/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Differentials.Conormal.InverseImage
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Differentials.Conormal.ChangeOfPresentation
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedImmersion
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous.Restrict

/-!
# Conormal sheaves of closed immersions

This file relates the conormal sheaf of a closed immersion to the cotangent sheaf of its
kernel ideal.  It also records the canonical comparisons associated to a factorization through
an open immersion.
-/

@[expose] public section

open CategoryTheory TopCat TopologicalSpace
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.Conormal

variable {Z U X : Scheme.{u}}

/-- On an open of the ambient scheme, a section of the kernel ideal maps to its cotangent
class and then to the sheafification of the sectionwise cotangent modules. -/
noncomputable def idealToCotangentApp (j : Z ⟶ U) (V : (Opens U)ᵒᵖ) :
    (RingedSpace.Hom.kernelIdealSheaf j.toShHom).val.obj V ⟶
      conormalObj (RingedSpace.Hom.commRingSheafPushforwardMap j.toShHom) V :=
  (SheafOfModules.RingedSite.KernelIdeal.sectionsIso
      (RingedSpace.Hom.commRingSheafPushforwardMap j.toShHom) V).hom ≫
    ConcreteCategory.ofHom
      (Ideal.toCotangent
        (conormalIdeal (RingedSpace.Hom.commRingSheafPushforwardMap j.toShHom) V))

/-- The adjoint-side square comparing the ambient structure map with its inverse-image
transpose. -/
theorem structureMapSquare (j : Z ⟶ U) :
    CommSq
      ((TopCat.Sheaf.pullbackPushforwardAdjunction
        CommRingCat.{u} j.toShHom.hom.base).unit.app U.sheaf)
      (RingedSpace.Hom.commRingSheafPushforwardMap j.toShHom)
      ((TopCat.Sheaf.pushforward CommRingCat.{u} j.toShHom.hom.base).map
        (RingedSpace.Hom.inverseImageStructureSheafHomComm j.toShHom))
      (𝟙 ((TopCat.Sheaf.pushforward CommRingCat.{u} j.toShHom.hom.base).obj Z.sheaf)) := by
  refine ⟨?_⟩
  simpa only [Category.comp_id, Functor.id_obj, Adjunction.homEquiv_unit,
    RingedSpace.Hom.inverseImageStructureSheafHomComm] using
    (Equiv.apply_symm_apply
      ((TopCat.Sheaf.pullbackPushforwardAdjunction
        CommRingCat.{u} j.toShHom.hom.base).homEquiv U.sheaf Z.sheaf)
      (RingedSpace.Hom.commRingSheafPushforwardMap j.toShHom))

/-- The inverse-image structure-sheaf map of an open immersion is an isomorphism. -/
theorem openImmersionStructureMap_isIso
    (k : U ⟶ X) [H : IsOpenImmersion k] :
    IsIso (RingedSpace.Hom.inverseImageStructureSheafHomComm k.toShHom) := by
  let stalkIso (x : U) :
      IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat x).map
        (RingedSpace.Hom.inverseImageStructureSheafHomComm k.toShHom).hom) := by
    let gamma0 :=
      (TopCat.Presheaf.stalkPullbackIso CommRingCat k.base X.presheaf x).hom
    let gamma1 :=
      (TopCat.Presheaf.stalkFunctor CommRingCat x).map
        (CategoryTheory.toSheafify (Opens.grothendieckTopology U)
          ((TopCat.Presheaf.pullback CommRingCat k.base).obj X.presheaf))
    let gamma2 :=
      (TopCat.Presheaf.stalkFunctor CommRingCat x).map
        ((TopCat.Sheaf.pullbackIso CommRingCat k.base).inv.app X.sheaf).hom
    let gamma :=
      gamma0 ≫ gamma1 ≫ gamma2
    have gamma0_isIso : IsIso gamma0 := by
      dsimp only [gamma0]
      infer_instance
    have gamma1_isIso : IsIso gamma1 := by
      dsimp only [gamma1]
      exact TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x CommRingCat _
    have gamma2_isIso : IsIso gamma2 := by
      dsimp only [gamma2]
      infer_instance
    have gamma01_isIso : IsIso (gamma0 ≫ gamma1) :=
      IsIso.comp_isIso' (f := gamma0) (h := gamma1) gamma0_isIso gamma1_isIso
    have gamma_isIso : IsIso gamma := by
      change IsIso ((gamma0 ≫ gamma1) ≫ gamma2)
      exact IsIso.comp_isIso' (f := gamma0 ≫ gamma1) (h := gamma2)
        gamma01_isIso gamma2_isIso
    have gamma_comp :
        gamma ≫ (TopCat.Presheaf.stalkFunctor CommRingCat x).map
          (RingedSpace.Hom.inverseImageStructureSheafHomComm k.toShHom).hom =
            k.stalkMap x := by
      let alpha := RingedSpace.Hom.inverseImageStructureSheafHomComm k.toShHom
      let constructedAdj :=
        CategoryTheory.Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
          (Opens.map k.toShHom.hom.base) CommRingCat
          (Opens.grothendieckTopology X) (Opens.grothendieckTopology U)
      have hsheaf :
          constructedAdj.unit.app X.sheaf ≫
              (TopCat.Sheaf.pushforward CommRingCat k.base).map
                ((TopCat.Sheaf.pullbackIso CommRingCat k.base).inv.app X.sheaf ≫ alpha) =
            RingedSpace.Hom.commRingSheafPushforwardMap k.toShHom := by
        dsimp only [alpha, constructedAdj]
        rw [Functor.map_comp]
        erw [← Category.assoc]
        dsimp only [TopCat.Sheaf.pullbackIso,
          CategoryTheory.Adjunction.leftAdjointUniq_inv_app]
        erw [Adjunction.unit_leftAdjointUniq_hom_app]
        change ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat k.base).homEquiv
          X.sheaf U.sheaf)
            (RingedSpace.Hom.inverseImageStructureSheafHomComm k.toShHom) =
              RingedSpace.Hom.commRingSheafPushforwardMap k.toShHom
        exact Equiv.apply_symm_apply
          ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat k.base).homEquiv
            X.sheaf U.sheaf)
          (RingedSpace.Hom.commRingSheafPushforwardMap k.toShHom)
      have stalkPushforward_naturality
          {F G : TopCat.Presheaf CommRingCat U} (phi : F ⟶ G) :
          F.stalkPushforward CommRingCat k.base x ≫
              (TopCat.Presheaf.stalkFunctor CommRingCat x).map phi =
            (TopCat.Presheaf.stalkFunctor CommRingCat (k x)).map
                ((TopCat.Presheaf.pushforward CommRingCat k.base).map phi) ≫
              G.stalkPushforward CommRingCat k.base x := by
        apply TopCat.Presheaf.stalk_hom_ext
          ((TopCat.Presheaf.pushforward CommRingCat k.base).obj F)
        intro V hx
        rw [TopCat.Presheaf.stalkPushforward_germ_assoc]
        erw [TopCat.Presheaf.stalkFunctor_map_germ]
        erw [TopCat.Presheaf.stalkFunctor_map_germ_assoc]
        erw [TopCat.Presheaf.stalkPushforward_germ]
        change phi.app (Opposite.op ((Opens.map k.base).obj V)) ≫ _ =
          phi.app (Opposite.op ((Opens.map k.base).obj V)) ≫ _
        rfl
      have htail :
          gamma2 ≫ (TopCat.Presheaf.stalkFunctor CommRingCat x).map alpha.hom =
            (TopCat.Presheaf.stalkFunctor CommRingCat x).map
              (((TopCat.Sheaf.pullbackIso CommRingCat k.base).inv.app X.sheaf ≫
                alpha).hom) := by
        dsimp only [gamma2]
        exact ((TopCat.Presheaf.stalkFunctor CommRingCat x).map_comp _ _).symm
      have htail' :
          gamma1 ≫ (TopCat.Presheaf.stalkFunctor CommRingCat x).map
              (((TopCat.Sheaf.pullbackIso CommRingCat k.base).inv.app X.sheaf ≫
                alpha).hom) =
            (TopCat.Presheaf.stalkFunctor CommRingCat x).map
              (CategoryTheory.toSheafify (Opens.grothendieckTopology U)
                  ((TopCat.Presheaf.pullback CommRingCat k.base).obj X.presheaf) ≫
                ((TopCat.Sheaf.pullbackIso CommRingCat k.base).inv.app X.sheaf ≫
                  alpha).hom) := by
        dsimp only [gamma1]
        exact ((TopCat.Presheaf.stalkFunctor CommRingCat x).map_comp _ _).symm
      dsimp only [gamma]
      simp only [Category.assoc]
      change gamma0 ≫ gamma1 ≫ gamma2 ≫
          (TopCat.Presheaf.stalkFunctor CommRingCat x).map alpha.hom = k.stalkMap x
      erw [htail]
      erw [htail']
      dsimp only [gamma0, TopCat.Presheaf.stalkPullbackIso,
        TopCat.Presheaf.stalkPullbackHom]
      simp only [Category.assoc]
      erw [stalkPushforward_naturality]
      have hpresheaf := congrArg (fun phi ↦ phi.hom) hsheaf
      dsimp only [constructedAdj] at hpresheaf
      change
        (TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat k.base).unit.app
              X.presheaf ≫
            (TopCat.Presheaf.pushforward CommRingCat k.base).map
              (CategoryTheory.toSheafify (Opens.grothendieckTopology U)
                  ((TopCat.Presheaf.pullback CommRingCat k.base).obj X.presheaf) ≫
                ((TopCat.Sheaf.pullbackIso CommRingCat k.base).inv.app X.sheaf ≫
                  alpha).hom) = k.toShHom.hom.c at hpresheaf
      let beta0 :=
        (TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat k.base).unit.app
          X.presheaf
      let beta1 :=
        (TopCat.Presheaf.pushforward CommRingCat k.base).map
          (CategoryTheory.toSheafify (Opens.grothendieckTopology U)
              ((TopCat.Presheaf.pullback CommRingCat k.base).obj X.presheaf) ≫
            ((TopCat.Sheaf.pullbackIso CommRingCat k.base).inv.app X.sheaf ≫
              alpha).hom)
      let rho := U.presheaf.stalkPushforward CommRingCat k.base x
      change beta0 ≫ beta1 = k.toShHom.hom.c at hpresheaf
      change
        (TopCat.Presheaf.stalkFunctor CommRingCat (k x)).map beta0 ≫
            (TopCat.Presheaf.stalkFunctor CommRingCat (k x)).map beta1 ≫ rho =
          (TopCat.Presheaf.stalkFunctor CommRingCat (k x)).map k.toShHom.hom.c ≫ rho
      calc
        _ = ((TopCat.Presheaf.stalkFunctor CommRingCat (k x)).map beta0 ≫
              (TopCat.Presheaf.stalkFunctor CommRingCat (k x)).map beta1) ≫ rho :=
          (Category.assoc _ _ _).symm
        _ = (TopCat.Presheaf.stalkFunctor CommRingCat (k x)).map
              (beta0 ≫ beta1) ≫ rho := by
          rw [(TopCat.Presheaf.stalkFunctor CommRingCat (k x)).map_comp]
        _ = _ := by
          rw [hpresheaf]
          rfl
    have gamma_comp_isIso :
        IsIso (gamma ≫ (TopCat.Presheaf.stalkFunctor CommRingCat x).map
          (RingedSpace.Hom.inverseImageStructureSheafHomComm k.toShHom).hom) := by
      rw [gamma_comp]
      exact inferInstanceAs (IsIso (k.toLRSHom.stalkMap x))
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ gamma
      ((TopCat.Presheaf.stalkFunctor CommRingCat x).map
        (RingedSpace.Hom.inverseImageStructureSheafHomComm k.toShHom).hom)
      gamma_isIso gamma_comp_isIso
  exact @TopCat.Presheaf.isIso_of_stalkFunctor_map_iso
    _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (RingedSpace.Hom.inverseImageStructureSheafHomComm k.toShHom) stalkIso

/-- The structure-sheaf presentation isomorphism induced by a factorization through an open
immersion. -/
noncomputable def factorizationPresentationIso
    (i : Z ⟶ X) (j : Z ⟶ U) (k : U ⟶ X) (h : j ≫ k = i)
    [IsOpenImmersion k] :
    (TopCat.Sheaf.pullback CommRingCat.{u} i.toShHom.hom.base).obj X.sheaf ≅
      (TopCat.Sheaf.pullback CommRingCat.{u} j.toShHom.hom.base).obj U.sheaf :=
  (TopCat.Sheaf.pullbackCongr (A := CommRingCat.{u})
      (congrArg (fun f : Z ⟶ X ↦ f.toShHom.hom.base) h)).symm.app X.sheaf ≪≫
    (TopCat.Sheaf.pullbackComp (A := CommRingCat.{u})
      j.toShHom.hom.base k.toShHom.hom.base).symm.app X.sheaf ≪≫
    (TopCat.Sheaf.pullback CommRingCat.{u} j.toShHom.hom.base).mapIso
      (@asIso _ _ _ _
        (RingedSpace.Hom.inverseImageStructureSheafHomComm k.toShHom)
        (openImmersionStructureMap_isIso k))

end AlgebraicGeometry.Scheme.Hom.Conormal
