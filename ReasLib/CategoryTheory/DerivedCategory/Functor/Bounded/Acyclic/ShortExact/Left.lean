/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic
public import ReasLib.CategoryTheory.Functor.Exactness.ShortExact
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
import Mathlib.Tactic.CrossRefAttribute

/-!
# Short exact sequences of bounded-above left-acyclic objects

This file is the left-derived dual of the bounded-below right-acyclic short-exact API.  It records
extension closure, the three useful acyclicity propagation rules, and the corresponding criteria
for a right exact functor to preserve a short exact row.
-/

@[expose] public section

open CategoryTheory.Limits

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B] [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteColimits F]

end CategoryTheory.Functor
