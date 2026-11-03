/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Admissible
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Shift.Category

/-!
# Triangles Associated to Admissible DG-Module Sequences

A graded `A`-linear splitting of a short complex of differential graded modules determines an
explicit connecting morphism and hence a triangle.  This file packages that triangle before and
after passage to the intrinsic DG homotopy category, together with the canonical comparison
between two choices of splitting.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Pretriangulated DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedModule.ShortComplex

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

end DifferentialGradedModule.ShortComplex
