/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.GradedModuleCat.Category
public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# Grading on quotients by ideal powers

For a homogeneous ideal `I` and a graded module `N`,
`AdicCompletion.Graded.idealPowerQuotientGrading` gives the degree pieces of
`N / I^n N`. Each piece is the image of the corresponding degree piece of
`N` under the quotient map.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u

namespace AdicCompletion.Graded

variable {A : Type u} [CommRing A]
variable {𝒜 : ℕ → Submodule ℤ A} [GradedAlgebra 𝒜]

/-- The image grading on the quotient of a graded module by an ideal-power submodule. -/
def idealPowerQuotientGrading (I : HomogeneousIdeal 𝒜) (N : GradedModuleCat 𝒜) (n : ℕ) :
    ℤ → Submodule ℤ (N.module ⧸ I.toIdeal ^ n • (⊤ : Submodule A N.module)) :=
  fun degree ↦ (N.grading degree).map
    ((Submodule.mkQ (I.toIdeal ^ n • (⊤ : Submodule A N.module))).restrictScalars ℤ)

end AdicCompletion.Graded
