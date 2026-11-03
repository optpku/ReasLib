/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Graded.Category
import StacksCheckRecall

@[expose] public section

open CategoryTheory GradedModule

universe x w v u

variable {ι : Type x}
variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]
variable [DecidableEq ι] [AddCommMonoid ι]
variable (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜]

/- Example 22.25.6 (Graded category of graded modules) (09MN): right graded modules over a
mathlib `GradedAlgebra` form a graded linear category whose total morphisms are finite sums of
homogeneous right-linear maps. -/

/- Homogeneous composition adds degrees and is exposed independently of totalization. -/

/- Total morphisms have a canonical map to their underlying right-linear maps. -/
#check @Right.Hom.toLinearMap

/- The degree-zero category has precisely the grading-preserving right-linear maps. -/

