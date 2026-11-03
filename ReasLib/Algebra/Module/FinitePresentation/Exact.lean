/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Finiteness.Finsupp
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite presentation in exact sequences

This leaf owns the exact-sequence closure properties of finitely presented
modules.
-/

@[expose] public section

universe u v w x

namespace Module

section

variable {R : Type u} [Ring R]
variable {M1 : Type v} [AddCommGroup M1] [Module R M1]
variable {M2 : Type w} [AddCommGroup M2] [Module R M2]
variable {M3 : Type x} [AddCommGroup M3] [Module R M3]

end

namespace Finite

section

variable (R : Type u) (M : Type v) [Semiring R] [AddCommMonoid M] [Module R M]

end

section

variable {R : Type u} [Ring R]
variable {M1 : Type v} [AddCommGroup M1] [Module R M1]
variable {M2 : Type w} [AddCommGroup M2] [Module R M2]
variable {M3 : Type x} [AddCommGroup M3] [Module R M3]

end

end Finite

namespace FinitePresentation

section

variable (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M]

end

end FinitePresentation
end Module
