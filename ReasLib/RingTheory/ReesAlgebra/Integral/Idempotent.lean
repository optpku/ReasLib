/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.ReesAlgebra.Integral
import Mathlib.Tactic.CrossRefAttribute

/-!
# Polynomial equations for idempotents modulo extended ideals

@stack 09XG

An element of an integral algebra which is idempotent modulo an extended ideal satisfies a
monic polynomial whose reduction is a product of equal powers of `X` and `X - 1`.
-/

@[expose] public section

open Polynomial

universe u v

namespace Algebra

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
variable [Algebra.IsIntegral A B]

end Algebra
