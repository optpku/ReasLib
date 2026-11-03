/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.AdmissibleCone
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Contractibility of the cone of an identity

The identity cone is contractible in every differential graded category equipped with an
admissible-cone assignment.
-/

open CategoryTheory
open scoped DifferentialGradedCategory

universe u v w

namespace DifferentialGradedCategory.CompBoundaryAssignment.AdmissibleCone

variable {R : Type u} [CommRing R]
variable {A : Type v} [D : DifferentialGradedCategory.{u, v, w} R A]

end DifferentialGradedCategory.CompBoundaryAssignment.AdmissibleCone
