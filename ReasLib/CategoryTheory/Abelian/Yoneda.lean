/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Functor.ReflectsIsomorphisms.Evaluation

/-!
# Detecting exactness by additive Yoneda functors

This file records the two endpoint-sensitive Yoneda criteria for a short complex in an abelian
category.  The statements use the canonical `ShortComplex.Exact`, `Mono`, and `Epi` predicates.
-/

@[expose] public section

open CategoryTheory.Limits Opposite

universe v u

namespace CategoryTheory.ShortComplex

variable {A : Type u} [Category.{v} A] [Abelian A]

end CategoryTheory.ShortComplex
