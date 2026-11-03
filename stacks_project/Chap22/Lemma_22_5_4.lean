/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy.Limits
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits DifferentialGradedCategory
open scoped DifferentialGradedCategory

universe u v w

variable {R : Type u} [CommRing R]
variable (A : CochainDGAlgebra.{u, v} R)

/- Lemma 22.5.4 (1) (09JR): the intrinsic homotopy category of right DG `A`-modules
has arbitrary direct sums. -/

/- Lemma 22.5.4 (2) (09JR): the intrinsic homotopy category of right DG `A`-modules
has arbitrary products. -/

