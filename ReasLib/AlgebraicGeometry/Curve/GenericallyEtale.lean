/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.FieldTheory.Separable
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Differentials.Transitivity
public import ReasLib.AlgebraicGeometry.Scheme.Module.Support
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.FunctionFieldDegree
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve

/-!
# Imports for generic étaleness of curve morphisms

This module collects étale and unramified morphisms, separable field
extensions, and function-field degrees for use with smooth curves over a
field. It also exports the transitivity sequence for relative differentials
and the support of scheme module sheaves.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.RingedSpace
open AlgebraicGeometry.RingedSpace.Hom.Differentials
open AlgebraicGeometry.RingedSpace.Hom.Differentials.Transitivity
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Hom
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Curve

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
  [Curve X] [Curve Y] [Smooth X.hom] [Smooth Y.hom]

end AlgebraicGeometry.Curve
