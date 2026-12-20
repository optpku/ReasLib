/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Square
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

/-!
# Morphisms of algebraic spaces locally of finite presentation

The class `AlgebraicGeometry.AlgebraicSpace.LocallyOfFinitePresentation` defines
the property using étale maps from schemes to the source and target. In every
commutative square with these vertical maps, the definition requires the top
morphism of schemes to be locally of finite presentation.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.AlgebraicSpace

open MorphismProperty

/-- A morphism `f : X ⟶ Y` of algebraic spaces over `S` is locally of finite
presentation if every commutative square with étale vertical arrows from schemes
has locally-of-finite-presentation top arrow. -/
class LocallyOfFinitePresentation {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (f : X ⟶ Y) : Prop where
  /-- Every étale scheme square over `f` has locally-of-finite-presentation top
  arrow. -/
  of_etale {U V : Over S} (a : yoneda.obj U ⟶ X.functorOfPoints)
      (b : yoneda.obj V ⟶ Y.functorOfPoints) (h : U ⟶ V)
      (ha : (over (@AlgebraicGeometry.Etale)).presheaf a)
      (hb : (over (@AlgebraicGeometry.Etale)).presheaf b)
      (w : a ≫ f = yoneda.map h ≫ b) :
    AlgebraicGeometry.LocallyOfFinitePresentation h.left

namespace LocallyOfFinitePresentation

end LocallyOfFinitePresentation

end AlgebraicGeometry.AlgebraicSpace
