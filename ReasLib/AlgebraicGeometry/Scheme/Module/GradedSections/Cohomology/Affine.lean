/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.GradedSections.Cohomology.Power
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.NonvanishingOpen

/-!
# Twisted cohomology and affine nonvanishing opens

Positive-degree cohomology on the nonvanishing open of an invertible-module section vanishes
when that open is affine. On a quasi-compact and quasi-separated scheme, this implies that a
suitable power of the section annihilates every positive-degree cohomology class.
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
