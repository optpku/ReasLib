/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra.CommAlg
public import ReasLib.RingTheory.DirectLimit.Algebra.Tail
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Cofinal tails in `CommAlgCat`

This leaf packages a tail of a directed system of commutative rings as a
diagram of algebras over its base stage.  The categorical colimit statements
are necessarily single-universe: a cocone in `CommAlgCat.{u}` has its vertex
in `Type u`.
-/

@[expose] public section

open CategoryTheory Limits

universe u

noncomputable section

namespace CommAlgCat.DirectLimit.Tail

variable {I : Type u} [Preorder I] [IsDirectedOrder I]
variable {A : I → Type u} [∀ i, CommRing (A i)]

end CommAlgCat.DirectLimit.Tail
