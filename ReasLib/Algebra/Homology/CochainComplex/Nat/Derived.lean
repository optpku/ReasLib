/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Nonnegative complexes in the derived category

Extension by zero along the canonical embedding `ℕ → ℤ`, followed by the localization functor,
gives the direct realization of a nonnegative cochain complex in the derived category.  The
construction is independent of bounded-category presentations and applies in every abelian
category with a chosen derived category.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v u

namespace CochainComplex.Nat

variable (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- Extension by zero of a nonnegative cochain complex, viewed in the derived category. -/
@[stacks 01GY "derived realization of a nonnegative cochain complex"]
noncomputable def toDerived : CochainComplex C ℕ ⥤ DerivedCategory C :=
  ComplexShape.embeddingUpNat.extendFunctor C ⋙ DerivedCategory.Q

end CochainComplex.Nat
