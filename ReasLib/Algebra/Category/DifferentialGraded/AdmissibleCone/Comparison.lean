/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.DifferentialGraded.AdmissibleCone.Factorization
public import ReasLib.Algebra.Category.DifferentialGraded.AdmissibleCone.Triangle

/-!
# Comparison of Admissible Cone Triangles

Admissible short complexes compare to displayed cone triangles by triangle isomorphisms whose
third components are represented by explicit homotopy equivalences in the closed category.
-/

@[expose] public section

open CategoryTheory

universe u v w

namespace DifferentialGradedCategory.CompBoundaryAssignment.AdmissibleCone

variable {R : Type u} [CommRing R]
variable {A : Type v} [DifferentialGradedCategory.{u, v, w} R A]

end DifferentialGradedCategory.CompBoundaryAssignment.AdmissibleCone
