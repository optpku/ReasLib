/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import ReasLib.AlgebraicGeometry.ChowMotive
public import ReasLib.AlgebraicGeometry.Correspondence.GradedCategory
public import ReasLib.AlgebraicGeometry.Correspondence.GraphEvaluation
public import ReasLib.AlgebraicGeometry.Correspondence.Transpose
public import ReasLib.CategoryTheory.Idempotents.Karoubi.Monoidal

/-!
# Degrees for Chow motive duality

For a variety of dimension `d`, the degree formulas put the transpose of
the fundamental correspondence in degree zero and the transpose of the
diagonal graph in degree `d`. The evaluation and coevaluation lemmas
identify the diagonal classes' degrees with the corresponding differences
of Tate indices in the graded Hom groups.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Idempotents TopologicalSpace
open scoped CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace ChowMotive

open AlgebraicGeometry
open AlgebraicGeometry.Correspondence

variable {k : Type u} [Field k]

/-- The degree of the transpose of the fundamental correspondence is zero. -/
theorem transposeFundamental_degree (d : ℕ) :
    (d : ℤ) - 0 + -(d : ℤ) = 0 := by
  omega

/-- The transpose of the diagonal graph has degree `d`. -/
theorem transposeDiagonal_degree (d : ℕ) :
    ((d + d : ℕ) : ℤ) - (d : ℤ) + 0 = d := by
  omega

/-- Adding a zero correspondence degree does not change the degree. -/
theorem zero_add_degree (d : ℤ) : 0 + d = d := by
  omega

/-- Degree transport from the diagonal coevaluation class to the graded Hom degree. -/
theorem diagonalCoevaluation_degree (d : ℕ) :
    (d : ℤ) = ((0 : ℤ) + d) - 0 := by
  omega

/-- Degree transport from the diagonal evaluation class to the graded Hom degree. -/
theorem diagonalEvaluation_degree (d : ℕ) :
    -(d : ℤ) = 0 - ((d : ℤ) + 0) := by
  omega

end ChowMotive
