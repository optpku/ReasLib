/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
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
      exact (((TopCat.Sheaf.forget CommRingCat U) ⋙
        (TopCat.Presheaf.stalkFunctor CommRingCat x)).mapIso
          ((TopCat.Sheaf.pullbackIso CommRingCat k.base).symm.app X.sheaf)).isIso_hom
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
        let push := TopCat.Sheaf.pushforward CommRingCat k.base
        let adj := TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat k.base
        let comparison := (TopCat.Sheaf.pullbackIso CommRingCat k.base).inv.app X.sheaf
        have hunit : constructedAdj.unit.app X.sheaf ≫ push.map comparison =
            adj.unit.app X.sheaf :=
          Adjunction.unit_leftAdjointUniq_hom_app constructedAdj adj X.sheaf
        refine Eq.trans
          (b := (constructedAdj.unit.app X.sheaf ≫ push.map comparison) ≫ push.map alpha) ?_ ?_
        · exact (congrArg (fun f ↦ constructedAdj.unit.app X.sheaf ≫ f)
            (push.map_comp comparison alpha)).trans (Category.assoc _ _ _).symm
        refine Eq.trans (b := adj.unit.app X.sheaf ≫ push.map alpha) ?_ ?_
        · exact congrArg (fun f ↦ f ≫ push.map alpha) hunit
        exact (structureMapSquare k).w.trans (Category.comp_id _)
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
        let W := (Opens.map k.base).obj V
        have hxW : x ∈ W := hx
        let push := TopCat.Presheaf.pushforward CommRingCat k.base
        refine Eq.trans
          (b := F.germ W x hxW ≫ (TopCat.Presheaf.stalkFunctor CommRingCat x).map phi) ?_ ?_
        · exact TopCat.Presheaf.stalkPushforward_germ_assoc CommRingCat k.base F V x hx _
        refine Eq.trans (b := phi.app (Opposite.op W) ≫ G.germ W x hxW) ?_ ?_
        · exact TopCat.Presheaf.stalkFunctor_map_germ W x hxW phi
        refine Eq.trans (b := (push.map phi).app (Opposite.op V) ≫
          ((push.obj G).germ V (k.base x) hx ≫ G.stalkPushforward CommRingCat k.base x)) ?_ ?_
        · exact congrArg (fun f ↦ (push.map phi).app (Opposite.op V) ≫ f)
            (TopCat.Presheaf.stalkPushforward_germ CommRingCat k.base G V x hx).symm
        exact (TopCat.Presheaf.stalkFunctor_map_germ_assoc V (k.base x) hx (push.map phi)
          (G.stalkPushforward CommRingCat k.base x)).symm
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
      let pulledBack := (TopCat.Presheaf.pullback CommRingCat k.base).obj X.presheaf
      let toSheaf := CategoryTheory.toSheafify (Opens.grothendieckTopology U) pulledBack
      let psi : pulledBack ⟶ U.presheaf :=
        toSheaf ≫ ((TopCat.Sheaf.pullbackIso CommRingCat k.base).inv.app X.sheaf ≫ alpha).hom
      let push := TopCat.Presheaf.pushforward CommRingCat k.base
      let beta0 :=
        (TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat k.base).unit.app X.presheaf
      let beta1 := push.map psi
      let forgetSheaf := TopCat.Sheaf.forget CommRingCat X
      have hunit : forgetSheaf.map (constructedAdj.unit.app X.sheaf) =
          beta0 ≫ push.map toSheaf := by
        have h := Adjunction.map_restrictFullyFaithful_unit_app
          (L := Functor.sheafPullbackConstruction.sheafPullback (Opens.map k.base) CommRingCat
            (Opens.grothendieckTopology X) (Opens.grothendieckTopology U))
          (R := (Opens.map k.base).sheafPushforwardContinuous CommRingCat
            (Opens.grothendieckTopology X) (Opens.grothendieckTopology U))
          ((Functor.lanAdjunction (Opens.map k.base).op CommRingCat).comp
            (sheafificationAdjunction (Opens.grothendieckTopology U) CommRingCat))
          (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology X) CommRingCat)
          (Functor.FullyFaithful.id _) (Iso.refl _) (Iso.refl _) X.sheaf
        simp only [Functor.id_obj, Iso.refl_hom, NatTrans.id_app, Functor.map_id,
          Category.comp_id, Adjunction.comp_unit_app] at h
        exact h
      have hpresheaf : beta0 ≫ beta1 = k.toShHom.hom.c := by
        let comparison := ((TopCat.Sheaf.pullbackIso CommRingCat k.base).inv.app X.sheaf ≫
          alpha).hom
        refine Eq.trans (b := beta0 ≫ push.map toSheaf ≫ push.map comparison) ?_ ?_
        · exact congrArg (fun f ↦ beta0 ≫ f) (push.map_comp toSheaf comparison)
        refine Eq.trans (b := (beta0 ≫ push.map toSheaf) ≫ push.map comparison) ?_ ?_
        · exact (Category.assoc _ _ _).symm
        refine Eq.trans
          (b := forgetSheaf.map (constructedAdj.unit.app X.sheaf) ≫ push.map comparison) ?_ ?_
        · exact congrArg (fun f ↦ f ≫ push.map comparison) hunit.symm
        exact congrArg (fun f ↦ forgetSheaf.map f) hsheaf
      let stalk := TopCat.Presheaf.stalkFunctor CommRingCat (k.base x)
      let rho := U.presheaf.stalkPushforward CommRingCat k.base x
      change (stalk.map beta0 ≫ pulledBack.stalkPushforward CommRingCat k.base x) ≫
        (TopCat.Presheaf.stalkFunctor CommRingCat x).map psi = stalk.map k.toShHom.hom.c ≫ rho
      refine Eq.trans (b := stalk.map beta0 ≫ (pulledBack.stalkPushforward CommRingCat k.base x ≫
        (TopCat.Presheaf.stalkFunctor CommRingCat x).map psi)) ?_ ?_
      · exact Category.assoc _ _ _
      refine Eq.trans (b := stalk.map beta0 ≫ stalk.map beta1 ≫ rho) ?_ ?_
      · exact congrArg (fun f ↦ stalk.map beta0 ≫ f) (stalkPushforward_naturality psi)
      refine Eq.trans (b := (stalk.map beta0 ≫ stalk.map beta1) ≫ rho) ?_ ?_
      · exact (Category.assoc _ _ _).symm
      refine Eq.trans (b := stalk.map (beta0 ≫ beta1) ≫ rho) ?_ ?_
      · exact congrArg (fun f ↦ f ≫ rho) (stalk.map_comp beta0 beta1).symm
      exact congrArg (fun f ↦ stalk.map f ≫ rho) hpresheaf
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
