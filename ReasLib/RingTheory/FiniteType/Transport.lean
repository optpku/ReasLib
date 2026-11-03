/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Transport of finite type along algebra equivalences

This leaf contains only the neutral base-change principle for finite-type algebras.  Graded-algebra
specializations belong in their grading-specific leaves and depend on this file.
-/

@[expose] public section

universe u v w

namespace Algebra.FiniteType

variable {R T A : Type*}
variable [CommSemiring R] [CommSemiring T] [Semiring A]
variable [Algebra R T] [Algebra R A]

end Algebra.FiniteType
