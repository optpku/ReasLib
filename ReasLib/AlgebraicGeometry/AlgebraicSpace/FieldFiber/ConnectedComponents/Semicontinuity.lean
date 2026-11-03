/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Topology.LocallyConstant.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FieldFiber.ConnectedComponents
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Fiber.GeometricallyReduced

/-!
# Semicontinuity and local constancy of geometric fibre-component counts

The geometric fibre-component count of a proper, flat morphism of finite
presentation of algebraic spaces is lower semicontinuous on the target.
When the geometric fibres are reduced, this count is locally constant.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Topology

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
