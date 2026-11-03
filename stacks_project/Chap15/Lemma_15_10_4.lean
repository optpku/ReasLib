/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Jacobson.Polynomial
import StacksCheckRecall

/-!
# Lemma 15.10.4

@stack 0EM0
-/

@[expose] public section

open Polynomial

universe u v w w'

namespace Algebra

variable {A : Type u} {B : Type v} {B₁ : Type w} {B₂ : Type w'}
variable [CommRing A] [CommRing B] [CommRing B₁] [CommRing B₂]
variable [Algebra A B] [Module.Finite A B]
variable (I : Ideal A)
variable [Algebra (A ⧸ I) B₁] [Algebra (A ⧸ I) B₂]

-- Lemma 15.10.4 (0EM0): a distinguished closed-fiber product component supplies a monic
-- polynomial relation with reduction `(X - 1) * X ^ d`.

end Algebra
