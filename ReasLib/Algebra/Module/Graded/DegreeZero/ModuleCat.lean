/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import ReasLib.Algebra.Module.Graded.DegreeZero
public import ReasLib.Algebra.Module.GradedNatInt
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Degree-zero graded pieces in `ModuleCat`

This leaf owns the categorical presentation of a homogeneous piece of an integer-graded module.
The piece is viewed as a module over the degree-zero ring and its subtype inclusion is exposed as
a `ModuleCat` morphism.  The construction is independent of inverse systems and localization, so
degreewise limits and other consumers can share it directly.
-/

@[expose] public section

noncomputable section

universe uA vM

namespace GradedModule

variable {A : Type uA} [CommRing A]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]

end GradedModule
