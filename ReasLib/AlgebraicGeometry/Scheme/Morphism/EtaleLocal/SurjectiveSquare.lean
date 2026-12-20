/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.EtaleLocal

/-!
# Étale locality in surjective squares

For a property of scheme morphisms, `IsEtaleLocalInSurjectiveSquares` says that
the property holds for the top horizontal map of a commutative square if and
only if it holds for the bottom horizontal map, provided both vertical maps
are surjective and étale. The square need only commute.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A property of scheme morphisms is étale local in surjective squares if it has the same
truth value on the horizontal maps of every commutative square whose vertical maps are
surjective and étale. -/
class IsEtaleLocalInSurjectiveSquares (P : MorphismProperty Scheme.{u}) : Prop where
  /-- The property is invariant between the horizontal maps of a commutative square with
  surjective étale vertical maps. -/
  iff_of_square {U V X Y : Scheme.{u}} (h : U ⟶ V) (a : U ⟶ X)
      (b : V ⟶ Y) (f : X ⟶ Y) (sq : CommSq h a b f)
      [Etale a] [Surjective a] [Etale b] [Surjective b] :
    P h ↔ P f

namespace IsEtaleLocalAtSourceAndTarget

variable (P : MorphismProperty Scheme.{u})

end IsEtaleLocalAtSourceAndTarget

namespace IsEtaleLocalInSurjectiveSquares

variable (P : MorphismProperty Scheme.{u})

end IsEtaleLocalInSurjectiveSquares

end AlgebraicGeometry
