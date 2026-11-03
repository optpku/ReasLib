/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Category.Ring.Under.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Linearity
public import ReasLib.RingTheory.GradedAlgebra.DegreeZero

/-!
# Weight decompositions for module-valued functors

This module defines the Laurent maps and weight submodules associated to a nonnegatively graded
algebra, together with their behavior for module-valued functors satisfying flat base change.
-/

@[expose] public section

open CategoryTheory RingHom

noncomputable section

universe u

namespace GradedAlgebra

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable (𝒜 : ℕ → Submodule A B) [GradedAlgebra 𝒜]

end GradedAlgebra

namespace ModuleValuedFunctor

variable {A : CommRingCat.{u}} {B : Type u} [CommRing B] [Algebra A B]
variable (F : ModuleValuedFunctor.{u, u} A)

end ModuleValuedFunctor
