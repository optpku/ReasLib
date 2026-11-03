/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.SymmetricAlgebra.Kaehler
import StacksCheckRecall

/-!
# Lemma 15.9.12

@stack 07EV

The canonical owner records the conormal sequence associated to a finite-free presentation of the
generators of a symmetric algebra. Its tensor factors use the library-facing order
`SymmetricAlgebra A M ⊗[A] -`.
-/

@[expose] public section

open scoped TensorProduct
open Algebra

universe u v

namespace SymmetricAlgebra

variable {A : Type u} [CommRing A]
variable {M : Type v} [AddCommMonoid M] [Module A M]
variable {m : ℕ}

-- Lemma 15.9.12 (1) (07EV): the conormal sequence for a finite-free presentation of `M`.

-- Lemma 15.9.12 (2) (07EV): the canonical identification of the Kahler differentials.

end SymmetricAlgebra
