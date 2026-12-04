/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.NumericalType.SpecialFiber
public import ReasLib.AlgebraicGeometry.NumericalType.TopologicalGenus
public import ReasLib.AlgebraicGeometry.Scheme.Model.SpecialFiberDimension
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.Proper
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Proper
public import ReasLib.AlgebraicGeometry.Scheme.OverField.GeometricGenus

/-!
# Numerical and genus data for special fibres

This module re-exports the numerical-type setup for special fibres of regular
models and the topological genus of a numerical type, given by the edge count
plus one minus the vertex count. The imports also expose global-sections
cohomology, properness of fibres, and the geometric genus API for curves and
their components.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
