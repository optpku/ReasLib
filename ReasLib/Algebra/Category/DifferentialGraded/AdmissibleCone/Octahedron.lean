/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.AdmissibleCone.Pretriangulated
public import Mathlib.CategoryTheory.Triangulated.Triangulated
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Octahedra of admissible-cone triangles

The API accepts an explicit admissible-cone family and an explicit Mathlib pretriangulation.
It also exposes the canonical specialization to the pretriangulation constructed from that family.
-/

open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Triangulated

universe u v w

namespace DifferentialGradedCategory

variable {R : Type u} [CommRing R]
variable {A : Type v} [DifferentialGradedCategory.{u, v, w} R A]

namespace CompBoundaryAssignment.AdmissibleCones

end CompBoundaryAssignment.AdmissibleCones

end DifferentialGradedCategory

open DifferentialGradedCategory.CompBoundaryAssignment.AdmissibleCones
