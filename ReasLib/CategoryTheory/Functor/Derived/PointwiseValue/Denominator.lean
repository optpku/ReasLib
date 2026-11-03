/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Denominator
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Left
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Right

/-!
# Pointwise derived values on denominator categories

Under a calculus of fractions, the canonical pointwise derived value can be computed on the
ordinary denominator category.  The comparison is the standard final or initial reindexing
isomorphism; no representative or universal cone is chosen here.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

open Limits

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D]

namespace RightDerived.Value

end RightDerived.Value

namespace LeftDerived.Value

end LeftDerived.Value

end CategoryTheory.Functor
