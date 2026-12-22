/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Finiteness.Cardinality
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Point
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Local
public import ReasLib.AlgebraicGeometry.Scheme.Etale.ClosedPointFrobenius
public import ReasLib.AlgebraicGeometry.Scheme.Etale.FiniteGaloisFiber
public import ReasLib.CategoryTheory.Galois.Functoriality
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.Map

/-!
# Closed-point data for Frobenius

For a locally finite type scheme over a finite field, `residueCard` gives the
size of the residue field at a closed point. The module also identifies the
canonical geometric point above a closed point as the composite of the spectrum
map from an algebraic closure of the residue field and the residue-field point
of the scheme.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale
open CategoryTheory FiniteField TopologicalSpace
universe u
namespace AlgebraicGeometry.SchemeOverField
variable {k : Type u} [Field k]
variable (X : SchemeOverField k)

/-- The cardinality of the residue field at a closed point. -/
def residueCard [Finite k] [LocallyOfFiniteType X.hom] (v : closedPoints X.left) : ℕ :=
  Nat.card (X.left.residueField v.1)

/-- The residue cardinality unfolds to the cardinality of the residue field. -/
theorem residueCard_spec [Finite k] [LocallyOfFiniteType X.hom] (v : closedPoints X.left) :
    residueCard X v = Nat.card (X.left.residueField v.1) := rfl

/-- The canonical geometric point over a closed point is the residue-field point postcomposed
with the structural morphism. -/
theorem geometricPointOverClosedPoint_spec (v : closedPoints X.left) :
    geometricPointOverClosedPoint X v =
      GeometricPoint.map
        (specFieldGeometricPoint (X.left.residueField v.1)
          (AlgebraicClosure (X.left.residueField v.1)))
        (X.left.fromSpecResidueField v.1) := rfl

end AlgebraicGeometry.SchemeOverField
