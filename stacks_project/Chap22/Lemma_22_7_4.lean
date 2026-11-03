/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Admissible.Factorization
import StacksCheckRecall

@[expose] public section

open CategoryTheory DifferentialGradedModule
open DifferentialGradedModule.SplitMonoFactorization

universe u v w

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

/- Lemma 22.7.4 (1) (09JW): the canonical inclusion into
`L ⊞ mappingCone (𝟙 K)` followed by projection is the original map. -/

/- Lemma 22.7.4 (2) (09JW): the canonical inclusion is admissibly monic. -/

/- Lemma 22.7.4 (3) (09JW): the target inclusion is a section of the projection. -/

/- Lemma 22.7.4 (4) (09JW): projection followed by its section is homotopic to the
identity of the factorization object. -/

/- The construction supplies explicit graded retraction data and a reusable morphism-property
view of the projection. -/

