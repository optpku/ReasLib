/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.IdealPower.Torsion
public import ReasLib.Algebra.Homology.DerivedCategory.Linear
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction

@[expose] public section

/-!
# Vanishing of Local Cohomology Away from an Ideal

This module gives vanishing criteria for a right adjoint to the inclusion of derived modules
with ideal-power-torsion cohomology.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.DerivedCategory.LocalCohomology

variable {A : Type u} [CommRing A]

end CategoryTheory.DerivedCategory.LocalCohomology
