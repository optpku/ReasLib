/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowMotive
public import ReasLib.CategoryTheory.Graded
public import ReasLib.AlgebraicGeometry.Correspondence.GradedCategory

/-!
# Degree invariance under a Tate twist

In graded correspondences, the Hom degree uses the target Tate index
minus the source Tate index. The lemma `twistDegree` shows that adding
the same integer to both indices preserves this difference.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace ChowMotive

variable {k : Type u} [Field k]

/-- Simultaneously shifting two Tate indices preserves their difference. -/
theorem twistDegree (a b n : ℤ) : b - a = (b + n) - (a + n) := by
  omega

end ChowMotive
