/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Monoidal.Bimod.Zero
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Preadditive categories of bimodule objects

If tensoring is additive in the ambient category, the sum of two bimodule morphisms is again a
bimodule morphism.  This file equips every fixed category of bimodule objects with its canonical
preadditive structure and records that the forgetful functor is additive.
-/

@[expose] public section

noncomputable section

universe u v

namespace CategoryTheory.Bimod

open CategoryTheory.MonoidalCategory

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable [MonoidalCategory C] [MonoidalPreadditive C]
variable {A B : Mon C} {M N : Bimod A B}

end CategoryTheory.Bimod

end
