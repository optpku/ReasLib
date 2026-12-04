/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.ProjectionFormula
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.LocallyShiftedSingle
public import ReasLib.AlgebraicGeometry.Scheme.Differentials.Conormal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalCompleteIntersection.Finiteness
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Basic
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.PresentationDeterminant
public import ReasLib.AlgebraicGeometry.Scheme.CohenMacaulay
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension.GenericPoints
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Koszul

/-!
# Inputs for the upper-shriek fundamental class

This module re-exports the upper-shriek projection-formula interface together with
locally shifted modules, the conormal sequence for immersions, and determinant maps
for finite locally free presentations. It also gathers material on smooth and local
complete-intersection morphisms, pointwise Koszul factorizations, Cohen–Macaulay
schemes, and generic points of fibers.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.Scheme.Hom
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Compactification.Of.UpperShriek

open RingedSpace.ModuleDerived

end AlgebraicGeometry.Scheme.Compactification.Of.UpperShriek
