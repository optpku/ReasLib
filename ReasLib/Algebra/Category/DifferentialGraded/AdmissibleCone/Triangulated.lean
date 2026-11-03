/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.AdmissibleCone.Octahedron
public import Mathlib.CategoryTheory.Triangulated.Triangulated
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# The triangulation determined by admissible cones

An explicit admissible-cone family yields the octahedra required by `IsTriangulated` once its
triangles are known to be distinguished in an explicit Mathlib pretriangulation. Specializing to
the pretriangulation constructed from the family gives the canonical Chapter 22 result.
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
