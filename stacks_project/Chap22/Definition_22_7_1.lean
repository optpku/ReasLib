/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Admissible
import StacksCheckRecall

@[expose] public section

open CategoryTheory DifferentialGradedModule

universe u v w

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

/- Definition 22.7.1 (1) (09JT): a DG-module morphism is admissibly monic when its
underlying graded `A`-module morphism is split monic. -/

/- Definition 22.7.1 (2) (09JT): a DG-module morphism is admissibly epic when its
underlying graded `A`-module morphism is split epic. -/

/- Definition 22.7.1 (3) (09JT): an admissible short exact sequence of DG-modules is short
exact and split after forgetting only the differential. -/

/- A chosen splitting retains graded `A`-linearity and is the construction-facing view. -/

