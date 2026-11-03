/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Limits
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

variable {R : Type u} [CommRing R]
variable (A : CochainDGAlgebra.{u, w} R) (J : Type v)

/- Lemma 22.22.4 (09QI) (1), coproduct part: `DifferentialGradedModule.Derived.Category A`
has coproducts of arbitrary same-universe families. -/

/- Lemma 22.22.4 (09QI) (2): derived coproducts are represented by degreewise coproducts of
right differential graded `A`-modules. -/

/- Lemma 22.22.4 (09QI) (1), product part: `DifferentialGradedModule.Derived.Category A`
has products of arbitrary same-universe families. -/

/- Lemma 22.22.4 (09QI) (3): derived products are represented by degreewise products of right
differential graded `A`-modules. -/

