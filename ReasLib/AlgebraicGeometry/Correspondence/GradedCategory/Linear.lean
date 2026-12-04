/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Correspondence.Graded.DegreeZero
public import ReasLib.AlgebraicGeometry.Correspondence.GradedCategory

/-!
# Linearity imports for Tate-graded correspondences

This module re-exports the degree-zero correspondence imports and the
Tate-graded category degree formulas. These formulas express the grading
of identities, composition, and tensor products in terms of differences
of Tate indices.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Correspondence.GradedCategory

variable {k : Type u} [Field k]

end AlgebraicGeometry.Correspondence.GradedCategory

namespace AlgebraicGeometry.Correspondence.Graded

variable {k : Type u} [Field k]

end AlgebraicGeometry.Correspondence.Graded
