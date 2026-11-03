/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Additive
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Above.Basic

@[expose] public section

/-!
# Bounded-above derived tensor existence

@stack 064G
@stack 064H

This leaf records only the canonical `HasLeftDerivedFunctor` predicates for fixed-factor tensor
and extension of scalars. It deliberately does not select the resulting total derived functors
until their existence proofs are free of placeholders.
-/

noncomputable section

open CategoryTheory
open CategoryTheory.MonoidalCategory

universe u v

namespace ModuleCat.BoundedAbove

end ModuleCat.BoundedAbove
