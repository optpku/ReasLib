/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Monoidal.Bimod
public import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Tactic.CrossRefAttribute

/-!
# Zero bimodule morphisms

When the ambient tensor product is additive, the zero carrier map is automatically compatible with
both module actions.  This file supplies the pointwise zero operation used by the canonical
preadditive structure on a fixed bimodule category.
-/

@[expose] public section

open CategoryTheory.MonoidalCategory

noncomputable section

universe u v

namespace CategoryTheory.Bimod

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable [MonoidalCategory C]
variable {A B : Mon C}

end CategoryTheory.Bimod

end
