/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.Admissible
public import ReasLib.Algebra.Category.DifferentialGraded.Shift
public import Mathlib.CategoryTheory.Shift.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Admissible cones in differential graded categories

A compatible enriched shift canonically turns the formula `π d s` of a graded splitting into a
boundary morphism.  The API retains `CompBoundaryAssignment` as an explicit replacement point,
while `AdmissibleBoundary.assignment` supplies the canonical value used by ordinary downstream
code.  A cone chosen for every morphism remains observable data.
-/

open CategoryTheory

universe u v w

namespace DifferentialGradedCategory

variable {R : Type u} [CommRing R]
variable {A : Type v} [D : DifferentialGradedCategory.{u, v, w} R A]

namespace CompBoundaryAssignment

namespace AdmissibleCone

variable {x y : Comp R A} 

end AdmissibleCone

namespace AdmissibleCones

end AdmissibleCones

end CompBoundaryAssignment

namespace AdmissibleBoundary

namespace ConeSystem

end ConeSystem

end AdmissibleBoundary

end DifferentialGradedCategory
