/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite-free factorization criterion for flat modules

@stack 058E
-/

@[expose] public section

universe u v w

namespace Module.Flat

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Module.Flat
