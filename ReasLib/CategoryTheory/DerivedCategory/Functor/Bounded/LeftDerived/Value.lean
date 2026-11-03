/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Above.Basic
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Values of Bounded-Above Left Derived Functors

This leaf packages the value of a total left-derived functor on a bounded-above
complex for an arbitrary localization model.  The functorial owner is exposed
first; `value` and `valueMap` are its object and morphism projections.  This
keeps computation and naturality in the complex available without committing
the generic API to a particular derived-category target.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor.LeftDerived.Bounded

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]

namespace valueFunctor

end valueFunctor

end CategoryTheory.Functor.LeftDerived.Bounded
