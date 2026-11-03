/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Algebra.IsEpi.TensorSquare
import StacksCheckRecall

/-!
# Epimorphisms and tensor squares

@stack 04VN
-/

@[expose] public section

open scoped TensorProduct
open Algebra.TensorProduct

universe u v

section

variable {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S] [Algebra R S]

/- Lemma 10.107.1 (Stacks `04VN`): epimorphy, equality of the canonical tensor-square maps,
bijectivity of a canonical map, and bijectivity of tensor-square multiplication are equivalent. -/

end
