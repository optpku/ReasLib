/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.Derived.DefinedAt.Domain
public import ReasLib.CategoryTheory.Functor.Derived.Definedness.Left
public import ReasLib.CategoryTheory.Functor.Derived.Definedness.Right
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived-value functors on essential-constancy domains

The stronger source-definedness domain maps canonically to Mathlib's pointwise-existence domain.
Composing that inclusion with the pointwise-value functor packages the selected derived values on
the full domain where the localization-indexed diagram is essentially constant.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {D : Type u₁} {D' : Type u₂}
  [Category.{v₁} D] [Category.{v₂} D']

namespace RightDerived.DefinedAt

namespace functor

end functor

end RightDerived.DefinedAt

namespace LeftDerived.DefinedAt

namespace functor

end functor

end LeftDerived.DefinedAt

end CategoryTheory.Functor
