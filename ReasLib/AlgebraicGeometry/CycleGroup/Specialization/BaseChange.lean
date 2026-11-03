/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.CycleGroup.FlatBaseChange
public import ReasLib.AlgebraicGeometry.CycleGroup.Reindex
public import ReasLib.AlgebraicGeometry.Scheme.BaseChange.DiscreteValuation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction.FlatCompatibility
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.BaseChange

/-!
# Base change and specialization of cycles

The generic- and special-fibre cycle maps along an extension of discrete
valuation rings are residue-field flat pullbacks followed by fibre comparison.
Specialization commutes with these two base-change maps.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.AffineBaseChange

noncomputable section

universe u

namespace AlgebraicGeometry.CycleGroup

end AlgebraicGeometry.CycleGroup
