/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Graded.LowerBound
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GradedSections

/-!
# Truncated twisted section modules

This file records lower truncations of integer-graded twisted global sections and the
homogeneous computation rule characterizing the canonical action of the section ring.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.GradedSections

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.GradedSections
