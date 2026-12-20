/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation

/-!
# Morphisms of scheme pre-relations

This module defines morphisms of scheme pre-relations, their elementary operations, and
cartesian morphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.PreRelation

universe u

/-- A morphism of scheme pre-relations consists of compatible maps on objects and arrows. -/
structure Hom {S : Scheme.{u}} {U U' : Over S} (P : PreRelation U)
    (Q : PreRelation U') where
  /-- The map between the objects carrying the relations. -/
  obj : U ⟶ U'
  /-- The map between the objects of related pairs. -/
  arrow : P.left ⟶ Q.left
  /-- Compatibility with the source projection. -/
  map_s : P.s ≫ obj = arrow ≫ Q.s
  /-- Compatibility with the target projection. -/
  map_t : P.t ≫ obj = arrow ≫ Q.t

namespace Hom

/-- A morphism of pre-relations is cartesian when its square formed by the source maps is a
pullback square of schemes. -/
def IsCartesian {S : Scheme.{u}} {U U' : Over S} {P : PreRelation U}
    {Q : PreRelation U'} (f : Hom P Q) : Prop :=
  IsPullback f.arrow.left P.s.left Q.s.left f.obj.left

end Hom

end AlgebraicGeometry.Scheme.PreRelation
