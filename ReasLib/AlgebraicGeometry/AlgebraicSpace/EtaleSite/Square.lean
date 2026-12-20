/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
import Mathlib.Tactic.CrossRefAttribute

/-!
# Commutative squares of étale schemes over a morphism of algebraic spaces

An object of the small étale site of an algebraic space is a scheme étale over that space. An
`f`-square records a morphism of schemes `g : U ⟶ V` making the evident square over `f` commute.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A commutative square of schemes étale over a morphism `f : X ⟶ Y` of algebraic spaces: the
left edge is an object of `smallEtaleSite X`, the right edge is an object of `smallEtaleSite Y`,
and `map` is a morphism of schemes over `S` making the square commute. -/
@[stacks 03G3 "commutative squares indexing an f-map"]
structure EtaleSquare {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) where
  /-- The object `U` of the small étale site of `X`. -/
  left : smallEtaleSite X
  /-- The object `V` of the small étale site of `Y`. -/
  right : smallEtaleSite Y
  /-- The morphism of schemes over `S` from `U` to `V`. -/
  map : left.left ⟶ right.left
  /-- The square `U ⟶ X`, `V ⟶ Y`, `U ⟶ V` commutes with `f`. -/
  w : left.hom ≫ f = ofOverMap map ≫ right.hom

namespace EtaleSquare

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}

/-- Reconstruct an `f`-square from a pair of étale scheme objects and a commuting morphism of
schemes over `S`. -/
def ofSchemeMap (U : smallEtaleSite X) (V : smallEtaleSite Y) (g : U.left ⟶ V.left)
    (w : U.hom ≫ f = ofOverMap g ≫ V.hom) : EtaleSquare f where
  left := U
  right := V
  map := g
  w := w

end EtaleSquare

end AlgebraicGeometry.AlgebraicSpace
