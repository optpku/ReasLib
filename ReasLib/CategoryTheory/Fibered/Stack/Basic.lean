/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.StrongTrans
public import ReasLib.CategoryTheory.Sites.Descent.IndexedFunctor.DescentData.Basic
public import ReasLib.CategoryTheory.Fibered.Stack.Prestack

/-!
# The stack condition for fibered categories

A fibered category `p : S ⥤ C` is a stack over a site `(C, J)` when its canonical fiber
pseudofunctor satisfies the stack condition.  Descent-data transport is owned by the generic
indexed-functor API; this file keeps only the site-theoretic stack condition and its thin
strong-transformation specialization.

## Main declarations

* `CategoryTheory.IsStack.OnSite` — the site-theoretic stack condition on a projection functor.
* `CategoryTheory.Pseudofunctor.StrongTrans.descentFunctor` — the tagged specialization of
  `IndexedFunctor.mapDescentData`.
-/

@[expose] public section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory

open Functor Limits

variable {C : Type u₁} [Category.{v₁} C]
variable {S : Type u₂} [Category.{v₂} S]

/-! ## The stack condition -/

/-! ## Descent transport -/

namespace Pseudofunctor.StrongTrans

open Opposite

variable {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v₂, u₂}}
variable (η : Pseudofunctor.StrongTrans F G)
variable {ι : Type w} {U : C} {X : ι → C} (f : ∀ i, X i ⟶ U)

end Pseudofunctor.StrongTrans

end CategoryTheory
