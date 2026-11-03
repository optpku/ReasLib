/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.GradedSections.Cohomology

/-!
# Powers of sections on twisted cohomology

Vanishing of a degree-zero class after localization at a section is detected by the vanishing
of a suitable homogeneous component after multiplication by a power of that section.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open scoped AlgebraicGeometry DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.GradedSections

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.Modules.GradedSections
