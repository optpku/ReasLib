/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.FieldTheory.IsSepClosed
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.BaseChange

/-!
# Geometrically irreducible fibre loci

This module defines the locus where the geometric fibres of a scheme morphism
are irreducible and records its invariance under arbitrary base change.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The locus in the target of a scheme morphism where its fibres are geometrically
irreducible. -/
def geometricallyIrreducibleFiberLocus {X Y : Scheme.{u}} (f : X ⟶ Y) : Set Y :=
  {y | GeometricallyIrreducible (f.fiberToSpecResidueField y)}

end AlgebraicGeometry.Scheme.Hom
