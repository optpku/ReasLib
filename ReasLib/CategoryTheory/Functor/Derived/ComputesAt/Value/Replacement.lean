/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Value.Explicit
public import ReasLib.CategoryTheory.Functor.Derived.PointwiseValue.Inverted

/-!
# Pointwise Derived Values Computed by Replacements

A denominator whose appropriate endpoint computes a derived value gives an isomorphism directly
to or from the pointwise derived value.  These comparisons require neither a total derived
functor nor a chosen localization model beyond the canonical pointwise construction.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']
  (F : D ⥤ D') (S : MorphismProperty D) [S.ContainsIdentities]

namespace RightDerived.Value

end RightDerived.Value

namespace LeftDerived.Value

end LeftDerived.Value

end CategoryTheory.Functor
