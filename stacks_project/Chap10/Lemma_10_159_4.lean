/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Directed
public import Mathlib.Algebra.FreeAlgebra.Cardinality
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import StacksCheckRecall

@[expose] public section

/-!
# Lemma 10.159.4

@stack 0GIL

A flat algebra is the filtered union of its flat subalgebras whose cardinality is bounded by
`#A ⊔ ℵ₀`. If the ambient algebra is faithfully flat, every flat subalgebra in this family is
faithfully flat.
-/

open scoped Cardinal

universe u

namespace Subalgebra

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- An `A`-subalgebra of `B` is bounded flat when it is flat over `A` and has cardinality at most
`#A ⊔ ℵ₀`. -/
def IsFlatOfBoundedCardinality (S : Subalgebra A B) : Prop :=
  Module.Flat A S ∧ #S ≤ #A ⊔ ℵ₀

@[stacks 0GIL "directed-union support"]
#check @Subalgebra.coe_iSup_of_directed
@[stacks 0GIL "faithful-flatness descent support"]
#check @Module.FaithfullyFlat.of_comap_surjective

end Subalgebra
