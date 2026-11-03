/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Admissible.Octahedron
import StacksCheckRecall

@[expose] public section

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

universe u v w

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, w} R}

variable (alpha : K ⟶ L) (beta : L ⟶ M)

/- Lemma 22.10.2 (09KI): two admissibly monic maps of right DG modules have associated
distinguished cone triangles which form an octahedron in the intrinsic DG homotopy category. -/

/- TR4 for the canonical mapping-cone triangles is available without admissibility assumptions. -/

/- The three cone triangles are tied back to admissible associated rows by the reusable bridge
API. -/

