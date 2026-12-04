/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Correspondence.Graded

/-!
# Imports for degree-zero Chow correspondences

This module re-exports the graded correspondence imports. They bring together
graded categories, the geometry used to compose Chow correspondences, and the
graph correspondence imports.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry DirectSum TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.Correspondence.Graded

variable {k : Type u} [Field k]

namespace DegreeZero

end DegreeZero

end AlgebraicGeometry.Correspondence.Graded
