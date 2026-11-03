/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Descent

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

/-- Descent of a scheme-morphism property along surjective morphisms satisfying `Q`
whose source and target are affine. -/
class AffineDescendsAlong (P Q : MorphismProperty Scheme.{u}) : Prop where
  /-- Apply affine descent to a pullback square over affine source and target schemes. -/
  of_isPullback {A S' X S : Scheme.{u}} [IsAffine S'] [IsAffine S]
    {fst : A ⟶ S'} {snd : A ⟶ X} {p : S' ⟶ S} {f : X ⟶ S} :
    IsPullback fst snd p f → Surjective p → Q p → P fst → P f

namespace AffineDescendsAlong

variable (P Q : MorphismProperty Scheme.{u})

end AffineDescendsAlong

end AlgebraicGeometry
