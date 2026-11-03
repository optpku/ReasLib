/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Admissible.MappingConeComparison
import StacksCheckRecall

@[expose] public section

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

universe u v w

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, w} R}

/- Lemma 22.9.4 (1) (09KF): an associated triangle of an admissible DG-module short exact
sequence is isomorphic to the mapping-cone triangle of its first map, through the identity on the
first two vertices and the explicit projection `mappingCone S.f ⟶ S.X₃` on the third. -/

/- The comparison and inverse representatives are explicit DG-module maps. -/

variable (f : K ⟶ L)

/- Lemma 22.9.4 (2) (09KF): the canonical admissibly monic replacement of any DG-module map has
a cone triangle explicitly isomorphic to the original mapping-cone triangle. -/

/- The source cone triangle of the replacement comparison is associated to an admissible quotient
row. -/

/- More generally, admissible monomorphisms admit quotient rows whose associated triangles are
their standard mapping-cone triangles. -/

