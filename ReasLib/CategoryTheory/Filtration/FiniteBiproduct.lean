/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Biproduct
public import ReasLib.CategoryTheory.Filtration.Finite
public import ReasLib.CategoryTheory.Filtration.FinitePreadditive
public import ReasLib.CategoryTheory.Filtration.ZeroObject
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Binary Biproducts of Finite Filtered Objects

This leaf records the closure facts that let Mathlib lift binary products from filtered objects to
the full subcategory of finite filtrations. The resulting biproducts are canonical full-subcategory
constructions, rather than a second hand-built additive presentation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

noncomputable section

universe v u

namespace CategoryTheory.DecreasingFilteredObject

variable {C : Type u} [Category.{v} C] [HasZeroObject C]

namespace IsFinite

end IsFinite

namespace Finite

end Finite

end CategoryTheory.DecreasingFilteredObject
