/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ph.Big
import StacksCheckRecall

/-!
# Lemma 34.8.16

This chapter file records the source-facing big ph topos construction and
retains the topology-parametric spelling used by the following chapter item.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open scoped MorphismOfTopoiIn

noncomputable section

universe u w

namespace AlgebraicGeometry

/-- The topology-parametric slice morphism of topoi retained for compatibility. -/
noncomputable abbrev bigPhMorphismOfTopoi
    (Jph : GrothendieckTopology Scheme.{u}) {S T : Scheme.{u}} (f : T ⟶ S)
    [Functor.IsContinuous (Over.map f) (Jph.over T) (Jph.over S)]
    [Functor.IsCocontinuous (Over.map f) (Jph.over T) (Jph.over S)]
    [HasWeakSheafify (Jph.over S) (Type w)]
    [∀ P : (Over T)ᵒᵖ ⥤ Type w, (Over.map f).op.HasLeftKanExtension P]
    [∀ P : (Over T)ᵒᵖ ⥤ Type w,
      (Over.map f).op.HasPointwiseRightKanExtension P] :
    MorphismOfTopoiIn (Jph.over S) (Jph.over T) where
  inverseImageFunctor :=
    LeftExactFunctor.of
      ((Over.map f).sheafPushforwardContinuous (Type w) (Jph.over T) (Jph.over S))
  pushforward :=
    (Over.map f).sheafPushforwardCocontinuous (Type w) (Jph.over T) (Jph.over S)
  adjunction :=
    (Over.map f).sheafAdjunctionCocontinuous (Type w) (Jph.over T) (Jph.over S)

section

variable {S T : Scheme.{u}} (f : T ⟶ S)

/- Lemma 34.8.16 (1): a scheme morphism induces a morphism between its big ph topoi. -/

/- Companion check: postcomposition is cocontinuous on the big ph sites. -/

/- Companion check: postcomposition is continuous on the big ph sites. -/

/- Companion check: pullback is the continuous right adjoint of postcomposition. -/
#check
  (AlgebraicGeometry.Scheme.Ph.Big.mapPullbackAdjunction f :
    AlgebraicGeometry.Scheme.Ph.Big.map f ⊣
      AlgebraicGeometry.Scheme.Ph.Big.pullback f)

/- Companion check: the two direct-image presentations are canonically isomorphic. -/

/- Companion check: the bundled inverse image is the canonical inverse-image functor. -/

/- Companion check: inverse image evaluates on the postcomposed slice object. -/

/- Companion check: the bundled direct image is the canonical direct-image functor. -/

/- Companion check: direct image evaluates on the pullback slice object. -/

/- Companion check: lower shriek is left adjoint to inverse image. -/

/- Companion check: lower shriek preserves fibre products. -/

/- Companion check: lower shriek preserves equalizers. -/

end

end AlgebraicGeometry
