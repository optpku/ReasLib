/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Admissible.Replacement
import StacksCheckRecall

@[expose] public section

open CategoryTheory DifferentialGradedModule

universe u v w

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}
variable {n : ℕ}

/- Lemma 22.7.5 (09JX): every finite composable row of DG-modules has a comparison row
whose arrows are admissibly monic and whose comparison components are homotopy equivalences. -/

/- The pointwise companion exposes the conditions at the canonical `Fin` indices. -/

