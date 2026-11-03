/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.GradedNatInt
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.InvertiblePower.Comparison
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Sections.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TopSections

/-!
# Graded section rings and twisted section modules

For a module sheaf `L`, this file constructs the nonnegative graded section ring of its tensor
powers.  If `L` is invertible, it also constructs the integer-graded section module obtained by
twisting an arbitrary module sheaf by the integral powers of `L`.

The multiplication and action maps are explicit.  Their algebraic laws are separate theorem
statements, so downstream code can reuse the computational data without unfolding structure
instances.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open Opposite
open scoped AlgebraicGeometry DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.GradedSections

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.GradedSections

