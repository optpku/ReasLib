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

/-!
# Sieves as subfunctors of representable presheaves

A sieve on an object `U` determines a subfunctor of `yoneda.obj U` by taking, at each
object `T`, the arrows from `T` to `U` that lie in the sieve. Closure under precomposition
gives the restriction maps. Conversely, the component subsets of any subfunctor of
`yoneda.obj U` define a sieve because the subfunctor is closed under restriction.
This module gives both constructions and simp lemmas for membership.
-/

@[expose] public section

open CategoryTheory

namespace CategoryTheory.Sieve

universe u v

variable {C : Type u} [Category.{v} C] {U : C}

/-- The subfunctor of `yoneda.obj U` determined by a sieve on `U`. -/
def subfunctor (S : Sieve U) : Subfunctor (yoneda.obj U) where
  obj T := {f | S f}
  map f x hx := S.downward_closed hx f.unop

/-- The sieve on `U` determined by a subfunctor of `yoneda.obj U`. -/
def ofSubfunctor (R : Subfunctor (yoneda.obj U)) : Sieve U where
  arrows Y f := f ∈ R.obj (Opposite.op Y)
  downward_closed := by
    intro Y Z f hf g
    simpa using R.map g.op hf

/-- Membership in the subfunctor associated to a sieve is componentwise sieve membership. -/
@[simp] theorem mem_subfunctor (S : Sieve U) {T : Cᵒᵖ} (f : T.unop ⟶ U) :
    f ∈ (subfunctor S).obj T ↔ S f := Iff.rfl

/-- Membership in a sieve recovered from a subfunctor is componentwise subfunctor membership. -/
@[simp] theorem ofSubfunctor_apply (R : Subfunctor (yoneda.obj U)) {Y : C} (f : Y ⟶ U) :
    ofSubfunctor R f ↔ f ∈ R.obj (Opposite.op Y) := Iff.rfl

end CategoryTheory.Sieve
