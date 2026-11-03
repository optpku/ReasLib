/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.AdmissibleCone
public import ReasLib.Algebra.Category.DifferentialGraded.Homotopy.Preadditive
public import Mathlib.CategoryTheory.Shift.CommShift
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Triangles associated to admissible cones

An admissible cone determines a triangle in the homotopy category. Both the boundary assignment
and the cone remain explicit throughout the API, since they are observable choices.
-/

open CategoryTheory CategoryTheory.Pretriangulated

universe u v w

namespace DifferentialGradedCategory

variable {R : Type u} [CommRing R]
variable {A : Type v} [DifferentialGradedCategory.{u, v, w} R A]

namespace CompBoundaryAssignment

end CompBoundaryAssignment

namespace AdmissibleBoundary

end AdmissibleBoundary

namespace CompBoundaryAssignment.AdmissibleCone

section Pretriangulated

end Pretriangulated

end CompBoundaryAssignment.AdmissibleCone

end DifferentialGradedCategory
