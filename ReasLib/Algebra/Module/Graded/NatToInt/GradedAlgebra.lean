/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import ReasLib.Algebra.Module.Graded.NatToInt

/-!
# Integer extensions of naturally graded algebras

An internally `ℕ`-graded algebra has a canonical `ℤ`-grading obtained by putting every
negative-degree component equal to `⊥`.
-/

@[expose] public section

noncomputable section

universe uR uA

namespace DirectSum.Decomposition

variable {R : Type uR} {A : Type uA} [CommSemiring R] [Semiring A] [Algebra R A]

end DirectSum.Decomposition

end
