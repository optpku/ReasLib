/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.Scheme.Germ
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Etale.Basic

/-!
# Étale scheme squares through a point of a morphism of algebraic spaces

Properties of scheme-germ morphisms can be tested on étale scheme squares through a
fixed point. For étale-local properties, universal and existential testing agree.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace

/-- The global pointed map `h.left` sends the distinguished point of `(U.left, u)` to the
distinguished point of `(V.left, h.left u)`. -/
theorem ofOverGermHom_mapPoint {S : Scheme.{u}} {U V : Over S} (h : U ⟶ V) (u : U.left) :
    h.left (Scheme.Germ.of U.left u).point =
      (Scheme.Germ.of V.left (h.left u)).point :=
  rfl

namespace existsEtaleSquareAt

end existsEtaleSquareAt

namespace forallEtaleSquareAt

end forallEtaleSquareAt

end AlgebraicGeometry.AlgebraicSpace
