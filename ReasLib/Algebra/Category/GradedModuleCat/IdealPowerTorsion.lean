/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.GradedModuleCat.Category
public import ReasLib.Algebra.Module.IdealPower.Predicate
public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import ReasLib.CategoryTheory.Pro.Presentation
public import Mathlib.CategoryTheory.Localization.Construction
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Ideal-power torsion and graded modules

This module re-exports the category of integer-graded modules over a nonnegatively graded
commutative ring and the predicate for modules in which each element is annihilated by some power
of an ideal. It also re-exports sequential inverse systems and presentations of pro-objects,
along with category localization and linear quotient constructions.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u

namespace GradedModuleCat

variable {A : Type u} [CommRing A]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]

variable {𝒜}

end GradedModuleCat
