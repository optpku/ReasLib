/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Small
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import ReasLib.CategoryTheory.Limits.Over.FiniteConnected
public import ReasLib.CategoryTheory.Sites.Topos.ContinuousRightAdjoint.Computations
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
    relocalizationFunctor (𝟙 S) ⋙ Over.pullback f ≅
      smallEtalePullback f ⋙ relocalizationFunctor (𝟙 T) :=
  let forget (X : Scheme.{u}) := Scheme.Etale.forget X
  Functor.associator (forget S) (Over.map (𝟙 S)) (Over.pullback f) ≪≫
    Functor.isoWhiskerLeft (forget S)
      (Functor.isoWhiskerRight (Over.mapId S) (Over.pullback f) ≪≫
        Functor.leftUnitor (Over.pullback f)) ≪≫
    (show forget S ⋙ Over.pullback f ≅ smallEtalePullback f ⋙ forget T from
      Iso.refl _) ≪≫
    Functor.isoWhiskerLeft (smallEtalePullback f)
      ((Functor.rightUnitor (forget T)).symm ≪≫
        Functor.isoWhiskerLeft (forget T) (Over.mapId T).symm)

end AlgebraicGeometry.Scheme.Etale.SmallToBig
