/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Over.Topos
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

/-!
# Sheaf functors on slice sites with specified pullbacks

This leaf exposes the slice-site operations that depend on pullbacks while keeping the
chosen ambient pullback structure explicit.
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
namespace WithPullbacks

variable {C : Type uC} [Category.{vC} C]
variable {S T : C}

/-- Pullback on slice categories, selected by an explicit ambient pullback structure. -/
noncomputable def pullbackFunctor (h : HasPullbacks C) (f : T ⟶ S) : Over S ⥤ Over T :=
  -- Local instance justification (defeq pin): the explicit HasPullbacks argument selects the upstream pullback construction for this bridge.
  letI := h
  Site.pullbackFunctor f

/-- The postcomposition-pullback adjunction selected by an explicit ambient pullback structure. -/
noncomputable def mapPullbackAdjunction (h : HasPullbacks C) (f : T ⟶ S) :
    Site.mapFunctor f ⊣ pullbackFunctor h f :=
  -- Local instance justification (defeq pin): the explicit HasPullbacks argument selects the upstream pullback construction for this bridge.
  letI := h
  Site.mapPullbackAdjunction f

/-- Postcomposition between slice sites is cocontinuous. -/
theorem mapFunctor_isCocontinuous (J : GrothendieckTopology C) (f : T ⟶ S) :
    Functor.IsCocontinuous (Site.mapFunctor f) (J.over T) (J.over S) :=
  inferInstance

/-- Pullback selected by explicit ambient pullbacks is continuous between slice sites. -/
theorem pullbackFunctor_isContinuous
    (J : GrothendieckTopology C) (h : HasPullbacks C) (f : T ⟶ S) :
    Functor.IsContinuous (pullbackFunctor h f) (J.over S) (J.over T) := by
  -- Local instance justification (defeq pin): the explicit HasPullbacks argument selects the upstream pullback construction for this bridge.
  letI := h
  change Functor.IsContinuous (Site.pullbackFunctor f) (J.over S) (J.over T)
  infer_instance

namespace DirectImage

/-- The direct image from postcomposition agrees with the continuous presentation from an
explicitly selected pullback functor. -/
noncomputable def pullbackPresentation
    (J : GrothendieckTopology C) (h : HasPullbacks C) (f : T ⟶ S)
    [Functor.IsCocontinuous (Site.mapFunctor f) (J.over T) (J.over S)]
    [∀ P : (Over T)ᵒᵖ ⥤ Type w,
      (Site.mapFunctor f).op.HasPointwiseRightKanExtension P] :
    Site.directImage J f ≅
      (
       -- Local instance justification (proof-local temporary data): `sheafPushforwardContinuous` accepts continuity only as a typeclass argument.
       letI := pullbackFunctor_isContinuous J h f
       (pullbackFunctor h f).sheafPushforwardContinuous
        (Type w) (J.over S) (J.over T)) :=
  -- Local instance justification (defeq pin): the explicit HasPullbacks argument selects the upstream pullback construction for this bridge.
  letI := h
  Site.DirectImage.pullbackPresentation J f

end DirectImage

namespace Morphism

end Morphism

namespace LowerShriek

end LowerShriek

end WithPullbacks
end Site
end Over
end CategoryTheory
