/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Splitting
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Twist.LinearForm
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.GlobalSections


/-!
# Imports for splitting on projective space

This module re-exports the projective twist and linear-form interface together
with scheme-module imports for invertible modules and biproducts. It also
exports finite local rank and the global-section ring action on cohomology.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace

end AlgebraicGeometry.ProjectiveSpace
