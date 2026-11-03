/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.ComposableArrows.ZeroPrecomp
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Maps Between Zero-Precomposed Rows

Zero precomposition acts on morphisms of finite composable rows.  The
component at each new zero object is the identity, while the remaining tail
is the original row morphism.
-/

open CategoryTheory.Limits
open scoped ZeroObject

noncomputable section

universe v u

namespace CategoryTheory.ComposableArrows

variable {D : Type u} [Category.{v} D] [HasZeroMorphisms D] [HasZeroObject D]

namespace zeroPrecomp

end zeroPrecomp

end CategoryTheory.ComposableArrows
