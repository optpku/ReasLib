/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.AdmissibleCone.Triangle
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# The pretriangulation determined by admissible cones

An explicit family of admissible cones determines the distinguished triangles in the homotopy
category. The distinguished set is concrete data; the pretriangulated axioms are exposed as
separate proof obligations before they are assembled into a `Pretriangulated` structure.
-/

open CategoryTheory CategoryTheory.Pretriangulated

universe u v w

namespace DifferentialGradedCategory

variable {R : Type u} [CommRing R]
variable {A : Type v} [DifferentialGradedCategory.{u, v, w} R A]

namespace CompBoundaryAssignment.AdmissibleCones

namespace distinguishedTrianglesInK

section PretriangulatedAxioms

end PretriangulatedAxioms

end distinguishedTrianglesInK

end CompBoundaryAssignment.AdmissibleCones

end DifferentialGradedCategory

open DifferentialGradedCategory.CompBoundaryAssignment.AdmissibleCones
