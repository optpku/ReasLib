/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Correspondence.Category
public import ReasLib.AlgebraicGeometry.Correspondence.Monoidal
public import ReasLib.AlgebraicGeometry.Correspondence.Graph
public import ReasLib.AlgebraicGeometry.Correspondence.Chow
public import ReasLib.AlgebraicGeometry.Correspondence.TateGraded

/-!
# Degree identities for graded correspondences

The degree of a morphism between integer shifts is the target shift minus
the source shift. The identities in this module show that an identity
correspondence has degree zero, degrees add under composition, and the degree
for tensor products comes from adding the source shifts and the target shifts
separately.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Correspondence

variable {k : Type u} [Field k]

namespace GradedCategory

/-- Equality used to place identity correspondences in the graded Hom type. -/
theorem degree_id (n : ℤ) : 0 = n - n :=
  TateGraded.degree_id n

/-- Equality identifying the sum of composable correspondence degrees. -/
theorem degree_comp (a b c : ℤ) : (b - a) + (c - b) = c - a :=
  TateGraded.degree_comp a b c

/-- Equality identifying the tensor degree of two graded morphisms. -/
theorem degree_tensor (a₁ b₁ a₂ b₂ : ℤ) :
    (b₁ - a₁) + (b₂ - a₂) = (b₁ + b₂) - (a₁ + a₂) := by
  omega

end GradedCategory

end AlgebraicGeometry.Correspondence
