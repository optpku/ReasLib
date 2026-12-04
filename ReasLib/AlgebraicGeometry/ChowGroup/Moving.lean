/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.ProperIntersection
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction
public import ReasLib.AlgebraicGeometry.Scheme.Regular
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Properties
public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary.Affine
public import ReasLib.RingTheory.Catenary.Field

/-!
# Imports for moving algebraic cycles

This module collects prerequisites for moving cycles within their rational equivalence
classes to meet other cycles properly. The public imports provide Chow groups, the
proper-intersection condition for algebraic cycles, and scheme theory for regular
schemes and varieties over a field, including dimension functions and catenarity.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.CycleGroup

variable {k : Type u} [Field k]

end AlgebraicGeometry.CycleGroup
