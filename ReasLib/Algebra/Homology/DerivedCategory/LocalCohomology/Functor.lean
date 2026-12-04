/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.LocalCohomology.ClosedSupportModel
public import ReasLib.RingTheory.Ideal.FiniteGeneration.Family

/-!
# The closed-support model for local cohomology

This module reexports explicit finite generating families for an ideal and the closed-support
model built using the ordered Čech complex. The model uses tensor totalization and the
projection of the Čech complex to the regular module in degree zero to describe the
comparison with the identity functor.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory.LocalCohomology

variable {A : Type u} [CommRing A]

end CategoryTheory.DerivedCategory.LocalCohomology

end
