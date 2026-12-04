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

/-!
# Imports for Weil cohomology on smooth projective varieties

This module gathers the scheme and variety infrastructure for smooth
projective geometry, together with the imports for Chow motive duality,
Chow cohomology, and total Chow groups. It also re-exports the construction
of the finite set of relative dimension degrees at the generic points of a
quasi-compact scheme locally of finite type over its base.
-/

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
