/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Etale.IdempotentLift
import StacksCheckRecall

/-!
# Lemma 15.9.10

@stack 07M4
-/

@[expose] public section

open scoped TensorProduct

universe u v

namespace Algebra

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
variable [Algebra.IsIntegral A B]

-- Lemma 15.9.10 (07M4): an idempotent in the closed fiber of an integral algebra lifts after
-- an etale base change which induces an equivalence on the closed fiber.

end Algebra
