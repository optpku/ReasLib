/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.LocalComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RestrictToScheme.PresentationComparison
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pushforward.Composition
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-! # Structure modules and presentations of scheme restriction -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry (Scheme)

noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme

variable {S : Scheme.{u}}

/-! The two coefficient maps used by `unitMap` have explicit reverse transports.  The
first one is the inverse of the scheme restriction/global-sections comparison, while
the second one is the identity comparison for the presentation site. -/

end AlgebraicGeometry.AlgebraicSpace.Modules.RestrictToScheme
