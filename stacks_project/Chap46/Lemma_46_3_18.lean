/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.BaseChange
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

variable {A A' : CommRingCat.{u}}

/- Lemma 46.3.18: let `f : A ⟶ A'` be a ring map. If `F'` is adequate as a
module-valued functor on `A'`-algebras, then the functor
`B ↦ F'((Under.pushout f).obj B)`, equivalently `B ↦ F'(A' ⊗[A] B)`, is adequate
on `A`-algebras. The compatibility is the canonical identification of tensor functors
after restricting an `A'`-module to an `A`-module. -/

