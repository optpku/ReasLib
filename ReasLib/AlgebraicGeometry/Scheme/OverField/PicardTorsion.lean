/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Topology.KrullDimension
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Genus
public import ReasLib.AlgebraicGeometry.Scheme.OverField.GeometricGenus
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Multicross
public import ReasLib.RingTheory.DiscreteValuationRing.Extension.FieldRamification

/-!
# Picard torsion for curves over a field

This module collects Picard groups and torsion together with the geometry of
proper curves, including genus, geometric genus, and multicross singularities.
It also re-exports ramification material for field extensions of discrete
valuation rings. In the Picard group, torsion corresponds to line bundles
with a trivial positive tensor power.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

end AlgebraicGeometry.SchemeOverField

end
