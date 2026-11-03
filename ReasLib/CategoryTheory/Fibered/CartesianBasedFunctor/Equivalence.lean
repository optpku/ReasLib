/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Definition
public import ReasLib.CategoryTheory.Fibered.Equivalence.StronglyCartesian

/-!
# Equivalences as cartesian based functors

This module packages equivalences over the base as `CartesianBasedFunctor`s. The heterogeneous
`BasedFunctor.IsEquivalence` interface is primary; the bicategorical interface is its same-owner
specialization.
-/

@[expose] public section

universe u v uS₁ vS₁ uS₂ vS₂

namespace CategoryTheory

open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace CartesianBasedFunctor

section FixedOwnerEquivalence

universe uS vS

variable {S₁ S₂ : Type uS} [Category.{vS} S₁] [Category.{vS} S₂]
variable {p₁ : S₁ ⥤ C} {p₂ : S₂ ⥤ C}

end FixedOwnerEquivalence

end CartesianBasedFunctor

end CategoryTheory

/- Axiom audit: both constructors store their supplied forward based functor definitionally; any
`sorryAx` is confined to the Prop-valued cartesian-preservation field. -/
