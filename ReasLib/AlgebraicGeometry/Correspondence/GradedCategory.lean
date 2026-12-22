/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Affine
public import ReasLib.AlgebraicGeometry.Correspondence.Chow
public import ReasLib.AlgebraicGeometry.Correspondence.TateGraded

/-!
# Degree identities for graded correspondences

The degree of a morphism between integer shifts is the target shift minus
the source shift. `TateGraded.degree_id` and `TateGraded.degree_comp` give the
identities for units and composition. The tensor identity below uses the sums
of the source shifts and the target shifts.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Correspondence

variable {k : Type u} [Field k]

namespace GradedCategory

/-- Equality identifying the tensor degree of two graded morphisms. -/
theorem degree_tensor (a₁ b₁ a₂ b₂ : ℤ) :
    (b₁ - a₁) + (b₂ - a₂) = (b₁ + b₂) - (a₁ + a₂) := by
  omega

end GradedCategory

end AlgebraicGeometry.Correspondence
