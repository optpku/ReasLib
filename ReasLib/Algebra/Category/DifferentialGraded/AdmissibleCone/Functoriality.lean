/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.AdmissibleCone.Triangle
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Functoriality of admissible cones up to homotopy

A homotopy-commutative square has a map between any two displayed admissible cones.  The
construction-level API records strict compatibility with the cone legs; the triangle-level API
packages the resulting morphism in the DG homotopy category.
-/

open CategoryTheory

universe u v w

namespace DifferentialGradedCategory.CompBoundaryAssignment.AdmissibleCone

variable {R : Type u} [CommRing R]
variable {A : Type v} [DifferentialGradedCategory.{u, v, w} R A]

end DifferentialGradedCategory.CompBoundaryAssignment.AdmissibleCone
