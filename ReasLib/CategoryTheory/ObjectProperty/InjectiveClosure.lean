/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import Mathlib.CategoryTheory.ObjectProperty.Small
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Small Abelian Subcategories with Enough Injectives

This leaf isolates the set-theoretic closure used to reduce constructions in a large abelian
category to a small weak-Serre full subcategory with enough injectives. The owner is an existence
theorem, not a typeclass assumption: having enough injectives in the ambient category is the
mathematical input from which the smaller subcategory is obtained.
-/

@[expose] public section

open CategoryTheory

universe w v u

namespace CategoryTheory.ObjectProperty.InjectiveClosure

variable {A : Type u} [_root_.CategoryTheory.Category.{v} A] [Abelian A]

end CategoryTheory.ObjectProperty.InjectiveClosure
