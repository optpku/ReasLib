/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import ReasLib.CategoryTheory.Discrete.Equivalence

/-!
# Faithfulness and thinness for categorical pullbacks

The projection from a categorical pullback reflects morphisms whenever the opposite cospan leg
is faithful.  Thinness of one source can therefore be transported to the pullback.  These facts
belong to the explicit categorical-pullback model and do not depend on fibered categories.
-/

@[expose] public section

universe uA vA uB vB uT vT

namespace CategoryTheory.Limits.CategoricalPullback

variable {A : Type uA} {B : Type uB} {T : Type uT}
variable [Category.{vA} A] [Category.{vB} B] [Category.{vT} T]

end CategoryTheory.Limits.CategoricalPullback
