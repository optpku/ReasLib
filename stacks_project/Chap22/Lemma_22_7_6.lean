/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Admissible.HomotopyExact
import StacksCheckRecall

@[expose] public section

open CategoryTheory DifferentialGradedModule

universe u v w

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

/- Lemma 22.7.6 (09JY): for three admissible short exact rows, homotopy commutativity of
the four zero-endpoint squares makes the composite of the two middle maps null-homotopic. -/

/- The reusable core needs only the admissible middle row and its two adjacent
null-homotopies. -/

