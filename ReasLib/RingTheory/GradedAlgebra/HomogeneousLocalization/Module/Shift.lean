/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Graded.Shift.NatInt
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated
public import ReasLib.RingTheory.GradedAlgebra.HomogeneousLocalization.Away.Module

/-!
# Grading shifts after homogeneous localization

Multiplication by an integral power of the inverted homogeneous element compares degree-zero
homogeneous localizations of a graded module and its translated grading.
-/

@[expose] public section

noncomputable section

universe u

namespace HomogeneousLocalization.Away.Module

variable {A M : Type u} [CommRing A]
variable [AddCommGroup M] [Module A M]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]
variable (ℳ : ℤ → Submodule ℤ M) [SetLike.GradedSMul 𝒜 ℳ]

end HomogeneousLocalization.Away.Module
