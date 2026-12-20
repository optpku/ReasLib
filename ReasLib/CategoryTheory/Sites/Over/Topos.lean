/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.CategoryTheory.Limits.Over.FiniteConnected
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.CategoryTheory.Sites.Topos.ContinuousRightAdjoint.Computations
public import Mathlib.CategoryTheory.Limits.Types.Multiequalizer

/-!
# Sheaf functors on slice sites

This leaf packages the topology-independent part of the usual construction
attached to a morphism `f : T ⟶ S`: postcomposition on `Over T`, its pullback
right adjoint, and the induced sheaf and topos functors.  A topology on the
ambient category is the only site-specific input.  Concrete big-site modules
should provide the continuity and cocontinuity instances and use this API as
their neutral owner.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open scoped MorphismOfTopoiIn

noncomputable section

universe uC vC w

namespace CategoryTheory
namespace Over
namespace Site

variable {C : Type uC} [Category.{vC} C]
variable {S T : C}

/-- Postcomposition on slice categories. -/
abbrev mapFunctor (f : T ⟶ S) : Over T ⥤ Over S :=
  Over.map f

/-- Pullback on slice categories. -/
abbrev pullbackFunctor (f : T ⟶ S) [HasPullbacksAlong f] : Over S ⥤ Over T :=
  Over.pullback f

/-- The canonical postcomposition-pullback adjunction on slice categories. -/
abbrev mapPullbackAdjunction (f : T ⟶ S) [HasPullbacksAlong f] :
    mapFunctor f ⊣ pullbackFunctor f :=
  Over.mapPullbackAdj f

/-- The inverse-image functor on sheaves induced by postcomposition. -/
abbrev inverseImage (J : GrothendieckTopology C) (f : T ⟶ S)
    [Functor.IsContinuous (mapFunctor f) (J.over T) (J.over S)] :
    Sheaf (J.over S) (Type w) ⥤ Sheaf (J.over T) (Type w) :=
  (mapFunctor f).sheafPushforwardContinuous (Type w) (J.over T) (J.over S)

namespace InverseImage

end InverseImage

/-- The objectwise inverse-image computation as a canonical isomorphism. -/
noncomputable def InverseImage.objIso (J : GrothendieckTopology C) (f : T ⟶ S)
    [Functor.IsContinuous (mapFunctor f) (J.over T) (J.over S)]
    (𝒢 : Sheaf (J.over S) (Type w)) (U : Over T) :
    ((inverseImage J f).obj 𝒢).obj.obj (op U) ≅
      𝒢.obj.obj (op ((mapFunctor f).obj U)) :=
  Functor.sheafPushforwardContinuousObjObjIso (mapFunctor f) (Type w) 𝒢 U

/-- The direct-image functor on sheaves induced by postcomposition. -/
abbrev directImage (J : GrothendieckTopology C) (f : T ⟶ S)
    [Functor.IsCocontinuous (mapFunctor f) (J.over T) (J.over S)]
    [∀ P : (Over T)ᵒᵖ ⥤ Type w, (mapFunctor f).op.HasPointwiseRightKanExtension P] :
    Sheaf (J.over T) (Type w) ⥤ Sheaf (J.over S) (Type w) :=
  (mapFunctor f).sheafPushforwardCocontinuous (Type w) (J.over T) (J.over S)

/-- The objectwise direct-image computation as a canonical isomorphism. -/
noncomputable def DirectImage.objIso (J : GrothendieckTopology C) (f : T ⟶ S)
    [Functor.IsCocontinuous (mapFunctor f) (J.over T) (J.over S)]
    [∀ P : (Over T)ᵒᵖ ⥤ Type w, (mapFunctor f).op.HasPointwiseRightKanExtension P]
    [HasPullbacksAlong f]
    [Functor.IsContinuous (pullbackFunctor f) (J.over S) (J.over T)]
    (ℱ : Sheaf (J.over T) (Type w)) (U : Over S) :
    ((directImage J f).obj ℱ).obj.obj (op U) ≅
      ℱ.obj.obj (op ((pullbackFunctor f).obj U)) :=
  Functor.ContinuousRightAdjoint.pushforwardCocontinuousObjObjIso
    (mapFunctor f) (pullbackFunctor f) (Type w)
    (mapPullbackAdjunction f) ℱ U

/-- The bundled morphism of topoi presented cocontinuously by postcomposition. -/
@[stacks 04IY "underlying relocalization"]
noncomputable def morphismOfTopoi (J : GrothendieckTopology C) (f : T ⟶ S)
    [Functor.IsContinuous (mapFunctor f) (J.over T) (J.over S)]
    [Functor.IsCocontinuous (mapFunctor f) (J.over T) (J.over S)]
    [HasWeakSheafify (J.over S) (Type w)]
    [∀ P : (Over T)ᵒᵖ ⥤ Type w, (mapFunctor f).op.HasLeftKanExtension P]
    [∀ P : (Over T)ᵒᵖ ⥤ Type w, (mapFunctor f).op.HasPointwiseRightKanExtension P] :
    MorphismOfTopoiIn.{max uC vC, max uC vC, vC, vC, w} (J.over S) (J.over T) where
  inverseImageFunctor := LeftExactFunctor.of (inverseImage J f)
  pushforward := directImage J f
  adjunction := (mapFunctor f).sheafAdjunctionCocontinuous (Type w) (J.over T) (J.over S)

/-- The direct-image comparison with the continuous pullback presentation. -/
noncomputable def DirectImage.pullbackPresentation (J : GrothendieckTopology C)
    (f : T ⟶ S) [HasPullbacksAlong f]
    [Functor.IsCocontinuous (mapFunctor f) (J.over T) (J.over S)]
    [∀ P : (Over T)ᵒᵖ ⥤ Type w, (mapFunctor f).op.HasPointwiseRightKanExtension P]
    [Functor.IsContinuous (pullbackFunctor f) (J.over S) (J.over T)] :
    directImage J f ≅
      (pullbackFunctor f).sheafPushforwardContinuous (Type w) (J.over S) (J.over T) :=
  (Functor.ContinuousRightAdjoint.pushforwardContinuousIso
    (mapFunctor f) (pullbackFunctor f) (Type w) (mapPullbackAdjunction f)).symm

/-- The lower-shriek functor on slice sheaves. -/
abbrev lowerShriek (J : GrothendieckTopology C) (f : T ⟶ S)
    [Functor.IsContinuous (mapFunctor f) (J.over T) (J.over S)]
    [HasWeakSheafify (J.over S) (Type w)]
    [∀ P : (Over T)ᵒᵖ ⥤ Type w, (mapFunctor f).op.HasLeftKanExtension P] :
    Sheaf (J.over T) (Type w) ⥤ Sheaf (J.over S) (Type w) :=
  (mapFunctor f).sheafPullback (Type w) (J.over T) (J.over S)

/-- The lower-shriek/inverse-image adjunction on slice sheaves. -/
noncomputable def LowerShriek.adjunction (J : GrothendieckTopology C) (f : T ⟶ S)
    [Functor.IsContinuous (mapFunctor f) (J.over T) (J.over S)]
    [HasWeakSheafify (J.over S) (Type w)]
    [∀ P : (Over T)ᵒᵖ ⥤ Type w, (mapFunctor f).op.HasLeftKanExtension P] :
    lowerShriek J f ⊣ inverseImage J f :=
  (mapFunctor f).sheafAdjunctionContinuous (Type w) (J.over T) (J.over S)

namespace LowerShriek

end LowerShriek

namespace LowerShriek.Pullbacks

end LowerShriek.Pullbacks

end Site
end Over
end CategoryTheory
