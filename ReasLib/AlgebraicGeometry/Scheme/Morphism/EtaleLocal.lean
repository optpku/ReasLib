/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.CommSq

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

namespace Scheme

end Scheme

/-- A scheme-morphism property is étale local on source-and-target when it is stable under
étale precomposition and base change, and can be checked on pointwise étale squares. -/
class IsEtaleLocalAtSourceAndTarget (P : MorphismProperty Scheme.{u}) : Prop where
  /-- The property is preserved by precomposition with an étale morphism. -/
  respectsLeftEtale : P.RespectsLeft (@Etale : MorphismProperty Scheme.{u})
  /-- The property is preserved by base change along an étale morphism. -/
  stableUnderEtaleBaseChange :
    P.IsStableUnderBaseChangeAgainst (@Etale : MorphismProperty Scheme.{u})
  /-- The property holds exactly when it holds pointwise after passing to a commutative
  square with étale vertical morphisms. -/
  locality {X Y : Scheme.{u}} (f : X ⟶ Y) :
    P f ↔
      ∀ x : X, ∃ (U : X.Etale) (V : Y.Etale) (h : U.left ⟶ V.left) (u : U.left),
        U.hom u = x ∧ CommSq h U.hom V.hom f ∧ P h

namespace IsEtaleLocalAtSourceAndTarget

variable (P : MorphismProperty Scheme.{u})

/-- An étale-local-on-source-and-target property respects étale precomposition. -/
instance toRespectsLeftEtale [hP : IsEtaleLocalAtSourceAndTarget P] :
    P.RespectsLeft (@Etale : MorphismProperty Scheme.{u}) :=
  hP.respectsLeftEtale

/-- An étale-local-on-source-and-target property is stable under étale base change. -/
instance toStableUnderEtaleBaseChange [hP : IsEtaleLocalAtSourceAndTarget P] :
    P.IsStableUnderBaseChangeAgainst (@Etale : MorphismProperty Scheme.{u}) :=
  hP.stableUnderEtaleBaseChange

end IsEtaleLocalAtSourceAndTarget

end AlgebraicGeometry
