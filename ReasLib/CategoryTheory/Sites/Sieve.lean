/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.Sieves.Basic
public import Mathlib.CategoryTheory.Sites.Sieves.Functoriality
public import Mathlib.CategoryTheory.Sites.Sieves.Presheaf
public import Mathlib.CategoryTheory.Sites.Sieves.Presieve
public import Mathlib.CategoryTheory.Sites.Sieves.Shrink
import Mathlib.Tactic.CrossRefAttribute

/-!
# Generated sieves and pullbacks

This module records the order-theoretic universal property of the canonical
`Sieve.ofArrows` construction.  It is independent of any chosen site or
coverage, so it is available to every category-theoretic development using
families of arrows. It also bundles the canonical pullback of sieves as an
order homomorphism and records its defining membership rule.
-/

@[expose] public section

universe u v w

namespace CategoryTheory.Sieve

variable {C : Type u} [Category.{v} C] {U : C}

/-- Membership in a sieve is preserved by precomposition. -/
theorem precomp_mem (sieve : Sieve U) {T T' : C} (arrow : T ⟶ U)
    (h_arrow : sieve arrow) (g : T' ⟶ T) : sieve (g ≫ arrow) :=
  sieve.downward_closed h_arrow g

/-- Pullback along a morphism is an order homomorphism between the lattices of
sieves on its codomain and domain. -/
def pullbackOrderHom {V : C} (morphism : V ⟶ U) : Sieve U →o Sieve V where
  toFun := Sieve.pullback morphism
  monotone' := Sieve.pullback_monotone morphism

end CategoryTheory.Sieve
