/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Descent

/-!
# Descent along surjective morphisms between affine schemes

A morphism property `P` satisfies `AffineDescendsAlong P Q` if it descends
along surjective morphisms `S' ⟶ S` with property `Q` and with both schemes
affine. For any `X ⟶ S`, the criterion recovers `P` for this morphism from
`P` for its pullback `X ×[S] S' ⟶ S'`.
-/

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
