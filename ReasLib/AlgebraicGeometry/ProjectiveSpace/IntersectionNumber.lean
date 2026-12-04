/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.Fin.VecNotation
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Proper
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Twist.Invertible
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Variety
public import ReasLib.AlgebraicGeometry.Scheme.Module.Intersection.Number
public import ReasLib.AlgebraicGeometry.Scheme.Module.Intersection.Whole

/-!
# Intersection numbers on projective space

This module re-exports the intersection theory of invertible modules on closed subschemes
proper over a field, including the numerical polynomial and finite-difference descriptions
of intersection numbers. It also exports the intersection degree of the whole scheme and
the invertibility of the canonical twisting sheaves on standard projective space.
-/

@[expose] public section

universe u

open AlgebraicGeometry CategoryTheory Limits
open scoped AlgebraicGeometry

namespace AlgebraicGeometry.ProjectiveSpace

open Scheme.Modules
open Scheme.Modules.Intersection

end AlgebraicGeometry.ProjectiveSpace
