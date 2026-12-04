/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Principal
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line.Chart
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure.Integral
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FunctionField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction
public import ReasLib.AlgebraicGeometry.Scheme.UniversallyCatenary.Affine
public import ReasLib.RingTheory.Catenary.Field
public import Mathlib.Algebra.Field.Defs

/-!
# Function fields and divisors on the projective line

This module re-exports the standard affine chart coordinates `Y / X` and `X / Y` on the
projective line, together with the maps on function fields induced by morphisms of integral
schemes that preserve generic points. It also brings the principal-divisor and algebraic
cycle constructions into scope, along with relative dimension functions defined using
residue-field transcendence degrees.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveLine

variable (k : Type u) [Field k]

end AlgebraicGeometry.ProjectiveLine
