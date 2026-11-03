/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import ReasLib.CategoryTheory.Fibered.StronglyCartesian.Comparison
public import ReasLib.CategoryTheory.Fibered.StronglyCartesian.Property

/-!
# Composition criteria for strongly cartesian morphisms

This module collects functor-composition facts about mathlib's canonical
`Functor.IsStronglyCartesian` predicate.
-/

@[expose] public section

universe uA uB uC vA vB vC

namespace CategoryTheory.Functor

variable {A : Type uA} {B : Type uB} {C : Type uC}
variable [Category.{vA} A] [Category.{vB} B] [Category.{vC} C]

/- Proof strategy: apply the strongly cartesian universal property first to `G` and then to `F`;
the two factorization and uniqueness clauses compose. -/

end CategoryTheory.Functor
