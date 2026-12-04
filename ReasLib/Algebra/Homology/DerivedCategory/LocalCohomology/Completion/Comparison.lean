/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.Completion
public import ReasLib.Algebra.Module.IdealPower.Quotient

/-!
# Adic quotient towers and local cohomology

This module reexports the ideal-power quotients `M / I ^ n M` and their sequential inverse
system. It also exposes the tower obtained by placing each positive quotient in degree zero
and applying local cohomology with support in a second ideal.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open CategoryTheory.DerivedCategory.LocalCohomology

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.LocalCohomology.Completion

variable {A : Type u} [CommRing A]

end CategoryTheory.DerivedCategory.LocalCohomology.Completion
