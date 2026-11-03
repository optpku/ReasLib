/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.AdmissibleCone.Contractible
public import ReasLib.Algebra.Category.DifferentialGraded.DirectSum
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Admissibly monic factorizations

Using a cone on an identity and a binary biproduct, every closed morphism factors through an
admissibly monic map followed by a split homotopy equivalence.
-/

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace DifferentialGradedCategory.CompBoundaryAssignment.AdmissibleCone

variable {R : Type u} [CommRing R]
variable {A : Type v} [DifferentialGradedCategory.{u, v, w} R A]

end DifferentialGradedCategory.CompBoundaryAssignment.AdmissibleCone

namespace DifferentialGradedCategory.CompBoundaryAssignment.AdmissibleCones

variable {R : Type u} [CommRing R]
variable {A : Type v} [DifferentialGradedCategory.{u, v, w} R A]

end DifferentialGradedCategory.CompBoundaryAssignment.AdmissibleCones
