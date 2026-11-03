/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint
public import ReasLib.AlgebraicGeometry.Scheme.FieldValuedPoint.SeparableClosure
public import Mathlib.FieldTheory.Galois.Notation

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.GeometricPoint

variable {S : Scheme.{u}}

/-- The separable closure of the residue field inside the source field of a geometric point. -/
@[reducible] noncomputable def separableClosure (s : GeometricPoint S) :
    IntermediateField (S.residueField s.toFieldValuedPoint.image) s.K :=
  s.toFieldValuedPoint.separableClosureOfAlgClosed s.isAlgClosed

/-- The absolute Galois group of the residue field of a geometric point is the group of
automorphisms of its embedded separable closure. -/
abbrev absoluteGaloisGroup (s : GeometricPoint S) :=
  Gal(s.separableClosure / S.residueField s.toFieldValuedPoint.image)

/-- A geometric point is algebraic when its source field is an algebraic closure of its residue field. -/
def IsAlgebraic (s : GeometricPoint S) : Prop :=
  IsAlgClosure (S.residueField s.toFieldValuedPoint.image) s.K

end AlgebraicGeometry.Scheme.GeometricPoint
