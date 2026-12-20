/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.EtaleLocal.Descent
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.AtWorstNodal

/-!
# At-worst-nodal morphisms of algebraic spaces

A morphism of algebraic spaces is at-worst-nodal of relative dimension 1 when
every étale scheme square over it has at-worst-nodal top arrow.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A morphism `f : X ⟶ Y` of algebraic spaces over `S` is at-worst-nodal of
relative dimension 1 if every commutative square with étale vertical arrows from
schemes has at-worst-nodal top arrow. -/
class AtWorstNodal {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) : Prop where
  /-- Every étale scheme square over `f` has at-worst-nodal top arrow. -/
  of_etale {U V : Over S} (a : yoneda.obj U ⟶ X.functorOfPoints)
      (b : yoneda.obj V ⟶ Y.functorOfPoints) (h : U ⟶ V)
      (ha : (over (@AlgebraicGeometry.Etale)).presheaf a)
      (hb : (over (@AlgebraicGeometry.Etale)).presheaf b)
      (w : a ≫ f = yoneda.map h ≫ b) :
    AlgebraicGeometry.AtWorstNodal h.left

namespace AtWorstNodal

end AtWorstNodal

end AlgebraicGeometry.AlgebraicSpace
