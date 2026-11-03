/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Monoidal.Bimod.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Tactic.CrossRefAttribute

/-!
# Linear categories of bimodule objects

For a monoidal `R`-linear category whose tensor product is linear in each variable, scalar
multiplication of carrier maps preserves both bimodule actions.  Thus every fixed category of
bimodule objects is canonically `R`-linear.
-/

@[expose] public section

noncomputable section

universe w u v

namespace CategoryTheory.Bimod

open CategoryTheory.MonoidalCategory

variable {R : Type w} [Semiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear R C]
variable {A B : Mon C} {M N : Bimod A B}

end CategoryTheory.Bimod

end
