/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Pointwise Derived Functors and Denominators

This leaf records the denominator-inversion API shared by pointwise left and right derived
functors. It is formulated for an arbitrary localization class, independently of any concrete
model of a derived category.
-/

universe vC vH uC uH

namespace CategoryTheory.Functor

variable {C : Type uC} {H : Type uH}
  [Category.{vC} C] [Category.{vH} H]
  (W : MorphismProperty C) (F : C ⥤ H)

end CategoryTheory.Functor
