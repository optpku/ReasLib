/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Admissible.Strictification
import StacksCheckRecall

@[expose] public section

open CategoryTheory DifferentialGradedModule

universe u v w

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

/- Lemma 22.7.3 (1) (09JV): an admissibly monic top map lets one replace the right map
within its homotopy class so that the square commutes strictly. -/

/- Lemma 22.7.3 (2) (09JV): dually, an admissibly epic bottom map lets one replace the
left map within its homotopy class so that the square commutes strictly. -/

