/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Etale.Field
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Frobenius criteria for Kähler differentials

@stack 031W

This leaf records characteristic-`p` field-theoretic criteria for the kernel
of the universal Kähler derivation.
-/

@[expose] public section

namespace KaehlerDifferential.Frobenius

universe u v

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
variable {p : ℕ} [PerfectField k] [Fact p.Prime] [CharP k p]

end KaehlerDifferential.Frobenius
