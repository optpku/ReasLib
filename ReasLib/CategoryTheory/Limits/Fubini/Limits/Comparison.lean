/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Limits.Fubini.Limits.Basic

/-!
# Canonical limit Fubini comparisons

This leaf owns the canonical isomorphism from an iterated limit to the total limit and the
canonical isomorphism between the two orders of iteration.  Component formulas are isolated in
`Limits.Computations`.
-/

@[expose] public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Limits

open CategoryTheory Functor

variable {I : Type u₁} [Category.{v₁} I]
variable {J : Type u₂} [Category.{v₂} J]
variable {C : Type u₃} [Category.{v₃} C]

namespace DiagramOfCones

variable (M : I × J ⥤ C)

end DiagramOfCones

end CategoryTheory.Limits
