/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.ReesAlgebra.Integral.Idempotent
import StacksCheckRecall

/-!
# Lemma 15.9.9

@stack 09XG
-/

@[expose] public section

open Polynomial

universe u v

namespace Algebra

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
variable [Algebra.IsIntegral A B]

-- Lemma 15.9.9 (09XG): an integral element which is idempotent modulo an extended ideal
-- satisfies a monic equation reducing to equal powers of `X` and `X - 1`.

end Algebra
