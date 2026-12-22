/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Basic
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Restriction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InverseImage
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KernelIdeal.Exact
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SquareZeroExtension
public import ReasLib.CategoryTheory.Sites.LocalIsoDescent
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal.Quotient.Module
public import ReasLib.CategoryTheory.Sites.Ringed.Map

/-!
# Solutions of the first-order deformation equation on a ringed topos

After identifying underlying topoi, a first-order thickening of ringed topoi is a same-site
locally surjective square-zero morphism of commutative ring sheaves.  A solution of the
fixed extension diagram is a middle ring sheaf O' filling
`0 ⟶ G ⟶ O' ⟶ O ⟶ 0` over `0 ⟶ Ker π ⟶ O_{B'} ⟶ O_B ⟶ 0` so that the left vertical
arrow is the given map c of O_B-modules.

Inverse-image comparisons use the canonical library constructions. A further explicit-data
formulation can expose the preservation certificates of these inverse-image functors.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open SheafOfModules.RingedSite

noncomputable section

universe u v w

namespace SheafOfModules.RingedSite.FirstOrderThickening

/-- Inverse image of a morphism of commutative ring sheaves along a continuous functor of sites. -/
abbrev inverseImageHom
    {C D : Type u} [Category.{v} C] [Category.{v} D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (F : C ⥤ D) [F.IsContinuous J K]
    [HasWeakSheafify K CommRingCat.{w}]
    [∀ P : Cᵒᵖ ⥤ CommRingCat.{w}, F.op.HasLeftKanExtension P]
    {O_B' O_B : Sheaf J CommRingCat.{w}} (π : O_B' ⟶ O_B) :
    (F.sheafPullback CommRingCat.{w} J K).obj O_B' ⟶
      (F.sheafPullback CommRingCat.{w} J K).obj O_B :=
  (F.sheafPullback CommRingCat.{w} J K).map π

/-- The third term of `KernelIdeal.underlyingShortComplex π` is the additive sheaf of the
codomain ring sheaf. -/
noncomputable def underlyingTargetAdditiveIso
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [J.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
    {A Q : Sheaf J CommRingCat.{w}} (π : A ⟶ Q) :
    KernelIdeal.underlyingTarget π ≅ KernelIdeal.underlyingUnit Q :=
  (SheafOfModules.toSheaf (Sheaf.ringSheafOfComm A)).mapIso
      ((SheafOfModules.ChangeOfRings.pushforwardIso (Sheaf.ringSheafOfCommMap π)).app
        (unitModule J Q)) ≪≫
    (SheafOfModules.restrictScalarsCompToSheaf (Sheaf.ringSheafOfCommMap π)).app (unitModule J Q)

/-- Inverse image of commutative ring sheaves commutes with forgetting to additive sheaves. -/
noncomputable def inverseImageAdditiveIso
    {C D : Type u} [Category.{v} C] [Category.{v} D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (F : C ⥤ D) [F.IsContinuous J K]
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [J.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
    [K.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
    [HasWeakSheafify K CommRingCat.{w}]
    [HasWeakSheafify K RingCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [∀ P : Cᵒᵖ ⥤ CommRingCat.{w}, F.op.HasLeftKanExtension P]
    [∀ P : Cᵒᵖ ⥤ RingCat.{w}, F.op.HasLeftKanExtension P]
    [∀ P : Cᵒᵖ ⥤ AddCommGrpCat.{w}, F.op.HasLeftKanExtension P]
    [(forget₂ CommRingCat.{w} RingCat.{w}).PreservesLeftKanExtensions F.op]
    [(forget₂ RingCat.{w} AddCommGrpCat.{w}).PreservesLeftKanExtensions F.op]
    [K.PreservesSheafification (forget₂ CommRingCat.{w} RingCat.{w})]
    [K.PreservesSheafification (forget₂ RingCat.{w} AddCommGrpCat.{w})] :
    F.sheafPullback CommRingCat.{w} J K ⋙
        sheafCompose K (forget₂ CommRingCat.{w} RingCat.{w}) ⋙
        sheafCompose K (forget₂ RingCat.{w} AddCommGrpCat.{w}) ≅
      sheafCompose J (forget₂ CommRingCat.{w} RingCat.{w}) ⋙
        sheafCompose J (forget₂ RingCat.{w} AddCommGrpCat.{w}) ⋙
        F.sheafPullback AddCommGrpCat.{w} J K :=
  Functor.isoWhiskerRight
      (Functor.sheafPullback.compSheafComposeIso F
        (forget₂ CommRingCat.{w} RingCat.{w}) J K)
      (sheafCompose K (forget₂ RingCat.{w} AddCommGrpCat.{w})) ≪≫
    Functor.isoWhiskerLeft
      (sheafCompose J (forget₂ CommRingCat.{w} RingCat.{w}))
      (Functor.sheafPullback.compSheafComposeIso F
        (forget₂ RingCat.{w} AddCommGrpCat.{w}) J K)

/-- Inverse image identifies Ker(f⁻¹ t^♯) with f⁻¹(Ker t^♯), via the forgetful comparison of
CommRing and AddCommGrp pullbacks and preservation of kernels of the inverse image of t^♯. -/
noncomputable def kernelInverseImageIso
    {C D : Type u} [Category.{v} C] [Category.{v} D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (F : C ⥤ D) [F.IsContinuous J K]
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [J.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
    [K.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
    [HasWeakSheafify K CommRingCat.{w}]
    [HasWeakSheafify K RingCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [∀ P : Cᵒᵖ ⥤ CommRingCat.{w}, F.op.HasLeftKanExtension P]
    [∀ P : Cᵒᵖ ⥤ RingCat.{w}, F.op.HasLeftKanExtension P]
    [∀ P : Cᵒᵖ ⥤ AddCommGrpCat.{w}, F.op.HasLeftKanExtension P]
    [(forget₂ CommRingCat.{w} RingCat.{w}).PreservesLeftKanExtensions F.op]
    [(forget₂ RingCat.{w} AddCommGrpCat.{w}).PreservesLeftKanExtensions F.op]
    [K.PreservesSheafification (forget₂ CommRingCat.{w} RingCat.{w})]
    [K.PreservesSheafification (forget₂ RingCat.{w} AddCommGrpCat.{w})]
    {O_B' O_B : Sheaf J CommRingCat.{w}} (π : O_B' ⟶ O_B)
    [(F.sheafPullback AddCommGrpCat.{w} J K).PreservesZeroMorphisms]
    [PreservesLimit
      (parallelPair (SheafOfModules.unitUnderlyingMap (Sheaf.ringSheafOfCommMap π)) 0)
      (F.sheafPullback AddCommGrpCat.{w} J K)] :
    KernelIdeal.underlyingAdditive (inverseImageHom J K F π) ≅
      (F.sheafPullback AddCommGrpCat.{w} J K).obj
        (KernelIdeal.underlyingAdditive π) :=
  KernelIdeal.underlyingKernelIso (inverseImageHom J K F π) ≪≫
    kernel.mapIso
      (f := KernelIdeal.underlyingProjection (inverseImageHom J K F π))
      (SheafOfModules.unitUnderlyingMap (Sheaf.ringSheafOfCommMap (inverseImageHom J K F π)))
      (Iso.refl _) (underlyingTargetAdditiveIso (inverseImageHom J K F π)) rfl ≪≫
    kernel.mapIso
      (f := SheafOfModules.unitUnderlyingMap (Sheaf.ringSheafOfCommMap (inverseImageHom J K F π)))
      ((F.sheafPullback AddCommGrpCat.{w} J K).map
        (SheafOfModules.unitUnderlyingMap (Sheaf.ringSheafOfCommMap π)))
      ((inverseImageAdditiveIso J K F).app O_B')
      ((inverseImageAdditiveIso J K F).app O_B)
      ((inverseImageAdditiveIso J K F).hom.naturality π) ≪≫
    (PreservesKernel.iso (F.sheafPullback AddCommGrpCat.{w} J K)
      (SheafOfModules.unitUnderlyingMap (Sheaf.ringSheafOfCommMap π))).symm ≪≫
    (F.sheafPullback AddCommGrpCat.{w} J K).mapIso
      (kernel.mapIso
          (f := SheafOfModules.unitUnderlyingMap (Sheaf.ringSheafOfCommMap π))
          (KernelIdeal.underlyingProjection π) (Iso.refl _)
          (underlyingTargetAdditiveIso π).symm rfl ≪≫
        (KernelIdeal.underlyingKernelIso π).symm)

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [J.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
variable {O_B' O_B O : Sheaf J CommRingCat.{w}}
variable (π : O_B' ⟶ O_B) [Sheaf.IsLocallySurjective π]

variable [HasWeakSheafify J CommRingCat.{w}]
variable [J.WEqualsLocallyBijective CommRingCat.{w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable (hπ : KernelIdeal.IsSquareZero π)
variable (fSharp : O_B ⟶ O)
variable (G : SheafOfModules (Sheaf.ringSheafOfComm O))

variable {π hπ fSharp G c}

end SheafOfModules.RingedSite.FirstOrderThickening
