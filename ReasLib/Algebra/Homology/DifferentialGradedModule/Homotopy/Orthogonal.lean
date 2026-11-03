/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.Orthogonal
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived

/-!
# K-projective and K-injective differential graded modules

The canonical definitions are the left and right orthogonals of acyclic objects in the intrinsic
DG homotopy category.
-/

@[expose] public section

universe u v

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace DifferentialGradedModule.Homotopy

variable {R : Type u} [CommRing R]
variable (A : CochainDGAlgebra.{u, v} R)

end DifferentialGradedModule.Homotopy
