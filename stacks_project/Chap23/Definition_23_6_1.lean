/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.GradedAlgebra.Category
import StacksCheckRecall

@[expose] public section

universe u v

variable {R : Type u} [CommRing R]
variable (A : NonnegGradedAlgebra.{u, v} R)

/- Definition 23.6.1 (Tag 09PG): a divided-power structure on a strictly
graded-commutative nonnegatively graded algebra is the reusable structure on its positive-even
part, with the degree, normalization, product, sum, odd-product, and composition laws recorded
separately. -/

#check @NonnegGradedAlgebra

