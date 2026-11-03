/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.DirectSumDevissage.SuccessiveQuotient
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Kaplansky devissages and countable direct sums

This leaf owns the equivalence between an internal direct sum of countably generated modules and
an ordinal-indexed direct-sum devissage with countably generated successor quotients.
-/

universe u v w

namespace Module

variable {R : Type u} [Ring R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Module
