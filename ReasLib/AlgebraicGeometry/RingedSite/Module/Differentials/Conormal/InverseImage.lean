/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InverseImage
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Differentials.Conormal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KernelIdeal
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.Tactic.CrossRefAttribute

/-!
# Inverse image of conormal modules

This file constructs the conormal comparison attached to a commutative square of ring-sheaf
morphisms on two sites.  The input is the adjoint-side square, so the construction applies to an
arbitrary presentation rather than only to a chosen polynomial presentation.  The base arrow of a
composable presentation is deliberately absent: its conormal term depends only on the second
arrow.

The sectionwise map on `I / I ^ 2` is explicit.  Sheafification, extension of scalars, and the
pullback-pushforward adjunction then produce the sheaf comparison.  Representable flatness is used
only for invertibility, together with invertibility of the two transposed vertical maps.
-/

@[expose] public section

open CategoryTheory
open SheafOfModules.RingedSite.InverseImage

noncomputable section

universe u

namespace SheafOfModules
namespace RingedSite
namespace Conormal
namespace InverseImage
variable {C D : Type u} [Category.{u} C] [Category.{u} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable (F : C ⥤ D) [F.IsContinuous J K]
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [HasWeakSheafify K CommRingCat.{u}]
variable [HasWeakSheafify K AddCommGrpCat.{u}]
variable [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [∀ Q : Cᵒᵖ ⥤ CommRingCat.{u}, F.op.HasLeftKanExtension Q]

variable {P B : Sheaf J CommRingCat.{u}}
variable {P' B' : Sheaf K CommRingCat.{u}}
variable {alpha : P ⟶ B} {alpha' : P' ⟶ B'}

private theorem adjoint_square
    (middle : P ⟶ (F.sheafPushforwardContinuous CommRingCat.{u} J K).obj P')
    (target : B ⟶ (F.sheafPushforwardContinuous CommRingCat.{u} J K).obj B')
    (square : CommSq middle alpha
      ((F.sheafPushforwardContinuous CommRingCat.{u} J K).map alpha') target) :
    (ringPullback (J := J) (K := K) F).map alpha ≫ adjointMap F target =
      adjointMap F middle ≫ alpha' :=
  (F.sheafAdjunctionContinuous CommRingCat.{u} J K).homEquiv_naturality_right_square
    alpha target middle alpha' square.w.symm

private instance additiveForgetPreservesSheafification :
    K.PreservesSheafification
      (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}) where
  le := by
    intro P Q f hf
    have h := (K.W_iff_isLocallyBijective f).mp hf
    apply (K.W_iff_isLocallyBijective
      (Functor.whiskerRight f (forget₂ CommRingCat.{u} RingCat.{u} ⋙
        forget₂ RingCat.{u} AddCommGrpCat.{u}))).mpr
    constructor
    · exact ⟨fun x y hxy ↦ h.1.equalizerSieve_mem x y hxy⟩
    · exact ⟨fun x ↦ h.2.imageSieve_mem x⟩

private def additiveCoefficientIso [RepresentablyFlat F]
    (O : Sheaf J CommRingCat.{u}) :
    (F.sheafPullback AddCommGrpCat.{u} J K).obj
        ((sheafCompose J (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u})).obj O) ≅
      (sheafCompose K (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u})).obj
        ((ringPullback (J := J) (K := K) F).obj O) :=
  ((Functor.sheafPullback.compSheafComposeIso F
    (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u}) J K).app O).symm

private instance additivePullbackExact [RepresentablyFlat F] :
    CategoryTheory.Limits.PreservesFiniteLimits
      (F.sheafPullback AddCommGrpCat.{u} J K) := by
  apply Functor.sheafPullbackConstruction.preservesFiniteLimits

private def additiveVerticalIso [RepresentablyFlat F]
    {O : Sheaf J CommRingCat.{u}} {O' : Sheaf K CommRingCat.{u}}
    (m : O ⟶ (F.sheafPushforwardContinuous CommRingCat.{u} J K).obj O')
    [IsIso (adjointMap (J := J) (K := K) F m)] :
    (F.sheafPullback AddCommGrpCat.{u} J K).obj
        ((sheafCompose J (forget₂ CommRingCat.{u} RingCat.{u} ⋙
          forget₂ RingCat.{u} AddCommGrpCat.{u})).obj O) ≅
      (sheafCompose K (forget₂ CommRingCat.{u} RingCat.{u} ⋙
        forget₂ RingCat.{u} AddCommGrpCat.{u})).obj O' :=
  additiveCoefficientIso F O ≪≫
    (sheafCompose K (forget₂ CommRingCat.{u} RingCat.{u} ⋙
      forget₂ RingCat.{u} AddCommGrpCat.{u})).mapIso (asIso (adjointMap F m))

set_option backward.isDefEq.respectTransparency false in
private theorem additive_square [RepresentablyFlat F]
    (middle : P ⟶ (F.sheafPushforwardContinuous CommRingCat.{u} J K).obj P')
    (target : B ⟶ (F.sheafPushforwardContinuous CommRingCat.{u} J K).obj B')
    (square : CommSq middle alpha
      ((F.sheafPushforwardContinuous CommRingCat.{u} J K).map alpha') target)
    [IsIso (adjointMap (J := J) (K := K) F middle)]
    [IsIso (adjointMap (J := J) (K := K) F target)] :
    (F.sheafPullback AddCommGrpCat.{u} J K).map
        ((SheafOfModules.toSheaf (ringSheaf J P)).map (KernelIdeal.map alpha)) ≫
        (additiveVerticalIso F target).hom =
      (additiveVerticalIso F middle).hom ≫
        (SheafOfModules.toSheaf (ringSheaf K P')).map (KernelIdeal.map alpha') := by
  have hn := (Functor.sheafPullback.compSheafComposeIso F
    (forget₂ CommRingCat.{u} RingCat.{u} ⋙ forget₂ RingCat.{u} AddCommGrpCat.{u})
    J K).inv.naturality alpha
  change (F.sheafPullback AddCommGrpCat.{u} J K).map
      ((sheafCompose J (forget₂ CommRingCat.{u} RingCat.{u} ⋙
        forget₂ RingCat.{u} AddCommGrpCat.{u})).map alpha) ≫
      (additiveCoefficientIso F B).hom =
    (additiveCoefficientIso F P).hom ≫
      (sheafCompose K (forget₂ CommRingCat.{u} RingCat.{u} ⋙
        forget₂ RingCat.{u} AddCommGrpCat.{u})).map
        ((ringPullback (J := J) (K := K) F).map alpha) at hn
  have hs := congrArg
    ((sheafCompose K (forget₂ CommRingCat.{u} RingCat.{u} ⋙
      forget₂ RingCat.{u} AddCommGrpCat.{u})).map)
    (adjoint_square F middle target square)
  change (F.sheafPullback AddCommGrpCat.{u} J K).map
      ((sheafCompose J (forget₂ CommRingCat.{u} RingCat.{u} ⋙
        forget₂ RingCat.{u} AddCommGrpCat.{u})).map alpha) ≫
      ((additiveCoefficientIso F B).hom ≫ _) =
    ((additiveCoefficientIso F P).hom ≫ _) ≫
      (sheafCompose K (forget₂ CommRingCat.{u} RingCat.{u} ⋙
        forget₂ RingCat.{u} AddCommGrpCat.{u})).map alpha'
  change _ ≫ ((additiveCoefficientIso F B).hom ≫ _) = _
  rw [← Category.assoc, hn, Category.assoc]
  simpa only [Functor.map_comp, Category.assoc, Functor.mapIso_hom, asIso_hom] using
    congrArg (fun t ↦ (additiveCoefficientIso F P).hom ≫ t) hs

set_option backward.isDefEq.respectTransparency false in
private def additiveKernelIso [RepresentablyFlat F]
    (middle : P ⟶ (F.sheafPushforwardContinuous CommRingCat.{u} J K).obj P')
    (target : B ⟶ (F.sheafPushforwardContinuous CommRingCat.{u} J K).obj B')
    (square : CommSq middle alpha
      ((F.sheafPushforwardContinuous CommRingCat.{u} J K).map alpha') target)
    [IsIso (adjointMap (J := J) (K := K) F middle)]
    [IsIso (adjointMap (J := J) (K := K) F target)] :
    (F.sheafPullback AddCommGrpCat.{u} J K).obj
        ((SheafOfModules.toSheaf (ringSheaf J P)).obj (KernelIdeal.sheaf alpha)) ≅
      (SheafOfModules.toSheaf (ringSheaf K P')).obj (KernelIdeal.sheaf alpha') :=
  (F.sheafPullback AddCommGrpCat.{u} J K).mapIso (KernelIdeal.underlyingKernelIso alpha) ≪≫
    CategoryTheory.Limits.PreservesKernel.iso (F.sheafPullback AddCommGrpCat.{u} J K)
      ((SheafOfModules.toSheaf (ringSheaf J P)).map (KernelIdeal.map alpha)) ≪≫
    CategoryTheory.Limits.kernel.mapIso
      ((F.sheafPullback AddCommGrpCat.{u} J K).map
        ((SheafOfModules.toSheaf (ringSheaf J P)).map (KernelIdeal.map alpha)))
      ((SheafOfModules.toSheaf (ringSheaf K P')).map (KernelIdeal.map alpha'))
      (additiveVerticalIso F middle) (additiveVerticalIso F target)
      (additive_square F middle target square) ≪≫
    (KernelIdeal.underlyingKernelIso alpha').symm

section Reverse

variable [RepresentablyFlat F]
variable (middle : P ⟶ (F.sheafPushforwardContinuous CommRingCat.{u} J K).obj P')
variable (target : B ⟶ (F.sheafPushforwardContinuous CommRingCat.{u} J K).obj B')
variable (square : CommSq middle alpha
  ((F.sheafPushforwardContinuous CommRingCat.{u} J K).map alpha') target)
variable [(SheafOfModules.pushforward (underlyingMap F target)).IsRightAdjoint]
variable [IsIso (adjointMap (J := J) (K := K) F middle)]
variable [IsIso (adjointMap (J := J) (K := K) F target)]

end Reverse

section Canonical

variable {O₂ O₃ : Sheaf J CommRingCat.{u}}

/-- The inverse-image morphism obtained by applying ring-sheaf pullback. -/
@[stacks 08TM "inverse-image ring-sheaf morphism"]
abbrev pullbackMap (alpha : O₂ ⟶ O₃) :
    (ringPullback
        (J := J) (K := K) F).obj O₂ ⟶
      (ringPullback
        (J := J) (K := K) F).obj O₃ :=
  (ringPullback
    (J := J) (K := K) F).map alpha

end Canonical

end InverseImage
end Conormal
end RingedSite
end SheafOfModules
