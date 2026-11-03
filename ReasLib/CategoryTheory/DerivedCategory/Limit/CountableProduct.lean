/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Abelian.GrothendieckAxioms.CountableProducts
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Products
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Countable Products in Derived Categories

Exact countable products in an abelian category induce countable products in any chosen derived
localization.
-/

open CategoryTheory CategoryTheory.Limits

universe w v u uI

namespace CategoryTheory.DerivedCategory.Product

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

end CategoryTheory.DerivedCategory.Product
