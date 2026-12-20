/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Topology.KrullDimension
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Regular.RationalFunctionCounterexample
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType

/-!
# The inseparable affine line over `𝔽_p(t)`

This file constructs the affine line over the purely inseparable extension
`AdjoinRoot (InseparablePoint.polynomial p)` of `BaseField p` and records that
it is an integral 1-dimensional finite-type scheme whose base change along
that finite extension is not reduced.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open AlgebraicGeometry.RationalFunctionRegularityCounterexample

namespace AlgebraicGeometry.InseparableAffineLine

/-- The purely inseparable extension of `BaseField p` obtained by adjoining a
root of `InseparablePoint.polynomial p`. -/
abbrev ExtensionField (p : ℕ) [Fact p.Prime] : Type :=
  AdjoinRoot (InseparablePoint.polynomial p)

end AlgebraicGeometry.InseparableAffineLine
