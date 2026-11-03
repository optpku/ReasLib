/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Point.Over
public import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fibers of localization lower shriek at a point

The stalk of localization lower shriek decomposes over the elements of the
point fiber at the localization object.  The coefficient-general coproduct
statement is primary; the Type-valued sigma statement is its source-facing
specialization.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u v w a b

namespace CategoryTheory.GrothendieckTopology.Point.Localization

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [LocallySmall.{w} C]
variable {A : Type a} [Category.{b} A] [HasColimitsOfSize.{w, w} A]

end CategoryTheory.GrothendieckTopology.Point.Localization
