/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Etale-local lifting of idempotents

@stack 07LY
@stack 07M4

An idempotent modulo an ideal can be lifted after passing to an etale algebra whose closed fiber
is the original quotient.
-/

@[expose] public section

open scoped TensorProduct

universe u

namespace Algebra

variable {A : Type u} [CommRing A]

section IntegralBaseChange

universe v

variable {B : Type v} [CommRing B] [Algebra A B]

end IntegralBaseChange

end Algebra
