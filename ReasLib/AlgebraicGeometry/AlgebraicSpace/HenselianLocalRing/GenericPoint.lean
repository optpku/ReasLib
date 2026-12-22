/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import ReasLib.Algebra.Category.CommRingCat.ULift
public import Mathlib.RingTheory.Henselian
public import ReasLib.AlgebraicGeometry.Scheme.FieldValuedPoint
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Decent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Reduced
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PuncturedSpectrum
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Point.GenericPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RationalMap.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ResidueField

/-!
# Residue evaluation and henselian local rings at generic points

Evaluation on elementary étale neighbourhoods induces the canonical map from the
henselian local ring to the residue field. At a generic point of an integral
algebraic space this map is an isomorphism and the henselian local ring is a field.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

/-- The canonical residue-field spectrum, with its actual map to the base. -/
def residueSpecOver {X : AlgebraicSpace S} [IsDecent X] (x : Points X) : Over S :=
  (FieldValuedPoint.residuePoint x).overObj

namespace GenericPointComparison

end GenericPointComparison

end AlgebraicGeometry.AlgebraicSpace
