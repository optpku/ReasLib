/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Big

open CategoryTheory
open CategoryTheory.Limits
open Opposite
open scoped MorphismOfTopoiIn

universe u

/- Lemma 34.4.16: a scheme morphism induces the big étale morphism of topoi from
sheaves over its source to sheaves over its target. -/

#check
  (AlgebraicGeometry.Scheme.Etale.Big.map :
    ∀ {S T : AlgebraicGeometry.Scheme.{u}}, (T ⟶ S) → Over T ⥤ Over S)

#check
  (AlgebraicGeometry.Scheme.Etale.Big.pullback :
    ∀ {S T : AlgebraicGeometry.Scheme.{u}}, (T ⟶ S) → Over S ⥤ Over T)

#check
  (AlgebraicGeometry.Scheme.Etale.Big.mapPullbackAdjunction :
    ∀ {S T : AlgebraicGeometry.Scheme.{u}} (f : T ⟶ S),
      AlgebraicGeometry.Scheme.Etale.Big.map f ⊣
        AlgebraicGeometry.Scheme.Etale.Big.pullback f)

