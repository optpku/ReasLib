/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective

/-!
# Finite type points of an algebraic space

A point is of finite type when it admits a locally finite type field-valued
representative. Locally finite type morphisms preserve these points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- A point of an algebraic space is of finite type if it is represented by a
morphism `Spec(k) ⟶ X` that is locally of finite type. -/
def IsFiniteTypePoint {S : Scheme.{u}} {X : AlgebraicSpace S} (x : Points X) :
    Prop :=
  ∃ p : FieldValuedPoint X, LocallyOfFiniteType p.hom ∧ Points.mk p = x

namespace IsFiniteTypePoint

end IsFiniteTypePoint

/-- The set of finite-type points of an algebraic space. -/
def finiteTypePoints {S : Scheme.{u}} (X : AlgebraicSpace S) : Set (Points X) :=
  {x | IsFiniteTypePoint x}

namespace LocallyOfFiniteType

end LocallyOfFiniteType

end AlgebraicGeometry.AlgebraicSpace
