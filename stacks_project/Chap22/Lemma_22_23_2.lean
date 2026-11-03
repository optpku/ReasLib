/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Colimit.Sequential
import StacksCheckRecall

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

/- Lemma 22.23.2 (0CRL): for a sequential diagram of right differential graded modules over a DG
algebra, the derived image of its termwise colimit is a homotopy colimit. -/

/- The reusable owner exposes the canonical telescope presentation and its distinguished
triangle. -/

