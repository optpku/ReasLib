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

variable (i j : ℤ) (hij : i + 1 = j)

/- Lemma 22.7.2 (09JU): the connecting morphism defined by a graded `A`-linear splitting
induces the canonical boundary map of the underlying short exact sequence. -/

/- The construction-facing owner is a DG-module morphism whose coordinates are section,
differential, then retraction. -/

