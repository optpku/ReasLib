/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.GradedAlgebra.AlgHom
public import Mathlib.Topology.KrullDimension
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Properties
public import ReasLib.AlgebraicGeometry.ChowMotive.Duality
public import ReasLib.AlgebraicGeometry.ChowCohomology.Restriction
public import ReasLib.AlgebraicGeometry.ChowGroup.TotalFundamental

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped BigOperators DirectSum

universe u w y z

namespace WeilCohomology

namespace SmoothProjectiveChow

end SmoothProjectiveChow

namespace SmoothProjectiveContext

end SmoothProjectiveContext

namespace SmoothProjectiveVarietyContext

end SmoothProjectiveVarietyContext

end WeilCohomology
