/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Graded.Shift
import StacksCheckRecall

@[expose] public section

open GradedModule

universe w v u

section

variable {R : Type u} [CommRing R]
variable {A : Type v} [Ring A] [Algebra R A]
variable {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜]

/- Definition 22.11.3 (1) (0FQ1): for a right graded `A`-module `M`, the shift `M[k]`
has degree-`n` piece `M.grading (n + k)` and retains the right action. -/

/- Definition 22.11.3 (2) (0FQ1): for a left graded `A`-module `M`, the shift `M[k]`
has degree-`n` piece `M.grading (n + k)` and twists the action of degree `i` by
`((i * k).negOnePow : R)`. -/

/- The reusable API exposes both translated gradings and the homogeneous left-action formula. -/

/- The sign twist is an algebra automorphism, not an ad hoc shifted action. -/

/- The induced bimodule shifts remain available as compatibility constructions. -/

end
