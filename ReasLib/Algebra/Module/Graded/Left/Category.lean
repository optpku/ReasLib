/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Module.Graded.Left
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The category of left graded modules

Morphisms are `A`-linear maps which preserve every homogeneous piece of the chosen grading.
-/

@[expose] public section

noncomputable section

universe x w v u

open CategoryTheory

namespace GradedModule.Left

variable {ι : Type x} [DecidableEq ι] [AddMonoid ι]
variable {κ : Type x} [DecidableEq κ] [AddAction ι κ]
variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]
variable {𝒜 : ι → Submodule R A} [GradedAlgebra 𝒜]

/-- The additive group structure on a left graded module over a ring. -/
instance instAddCommGroup (M : Left.{x, w, v, u} 𝒜 κ) : AddCommGroup M :=
  Module.addCommMonoidToAddCommGroup A (M := M)

namespace Hom

end Hom

namespace Hom

end Hom

end GradedModule.Left
