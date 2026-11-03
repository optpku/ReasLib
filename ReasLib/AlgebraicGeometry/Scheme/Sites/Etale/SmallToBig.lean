/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Small
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Big
import Mathlib.Tactic.CrossRefAttribute

/-!
# Small étale morphism relations

This leaf owns the cross-layer composition API for the small and big étale
topoi.  Its API lives directly below `Etale.SmallToBig`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open AlgebraicGeometry
open scoped MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.SmallToBig

variable {S T : Scheme.{u}}

/-- Restriction to small étale objects commutes with base change on the big étale slices. -/
private noncomputable def pullbackRelocalizationIso (f : T ⟶ S) :
    relocalizationFunctor (𝟙 S) ⋙ Big.pullback f ≅
      smallEtalePullback f ⋙ relocalizationFunctor (𝟙 T) :=
  Functor.associator (MorphismProperty.Over.forget @Etale ⊤ S)
      (Over.map (𝟙 S)) (Big.pullback f) ≪≫
    Functor.isoWhiskerLeft (MorphismProperty.Over.forget @Etale ⊤ S)
      (Functor.isoWhiskerRight (Over.mapId S) (Big.pullback f) ≪≫
        Functor.leftUnitor (Big.pullback f)) ≪≫
    (MorphismProperty.Over.pullbackCompForgetIso (P := @Etale) (Q := ⊤) f).symm ≪≫
    Functor.isoWhiskerLeft (smallEtalePullback f)
      ((Functor.rightUnitor (MorphismProperty.Over.forget @Etale ⊤ T)).symm ≪≫
        Functor.isoWhiskerLeft (MorphismProperty.Over.forget @Etale ⊤ T) (Over.mapId T).symm)

end AlgebraicGeometry.Scheme.Etale.SmallToBig
