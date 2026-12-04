/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Ample
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Properties
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.LineConic
public import ReasLib.AlgebraicGeometry.Scheme.Gluing.LineConicQuotient
import Mathlib.Tactic.CrossRefAttribute

/-!
# Imports for line–conic identification quotients

This module re-exports the theory of lines and nonsingular conics in projective
three-space, along with the conditions on a proper birational morphism that
identifies the two curves. It also exposes the theory of ample invertible
sheaves and the standard properties of varieties over a field, including
properness and projectivity.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProjectiveSpace
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

end AlgebraicGeometry
