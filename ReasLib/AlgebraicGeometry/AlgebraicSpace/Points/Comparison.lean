/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Logic.Equiv.Defs
public import ReasLib.AlgebraicGeometry.Scheme.FieldValuedPoint
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points

/-!
# Scheme points versus algebraic-space points

A scheme over `S`, viewed as an algebraic space via `ofOver`, has field-valued points
canonically equivalent to the field-valued points of its underlying scheme. Passing to
equivalence classes yields a correspondence between the points of `X` as a scheme and the
points of `X` as an algebraic space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

namespace FieldValuedPoint

/-- View a field-valued point of the underlying scheme of `X : Over S` as a field-valued point
of the algebraic space `ofOver X`. -/
def ofScheme {X : Over S} (p : Scheme.FieldValuedPoint X.left) :
    FieldValuedPoint (ofOver X) :=
  FieldValuedPoint.of p.K (p.hom ≫ X.hom) (yoneda.map (Over.homMk p.hom))

/-- Recover the underlying scheme morphism of a field-valued point of `ofOver X`. -/
def toScheme {X : Over S} (q : FieldValuedPoint (ofOver X)) :
    Scheme.FieldValuedPoint X.left :=
  @Scheme.FieldValuedPoint.of X.left q.K q.field (yonedaEquiv q.hom).left

end FieldValuedPoint

namespace ofOver

end ofOver

end AlgebraicGeometry.AlgebraicSpace
