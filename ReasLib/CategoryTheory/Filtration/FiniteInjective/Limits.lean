/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.FiniteInjective
public import ReasLib.CategoryTheory.Filtration.FiniteBiproduct
public import ReasLib.CategoryTheory.Preadditive.Injective.Closure
public import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite Limits of Finite Filtered-Injective Objects

Finite filtered-injective objects contain a zero object and are closed under finite products.
Mathlib's object-property infrastructure therefore equips their full subcategory with the
canonical zero-object, finite-product, and finite-biproduct instances.
-/

@[expose] public section

open CategoryTheory Limits ObjectProperty

universe v u

noncomputable section

namespace CategoryTheory

namespace DecreasingFilteredObject.Finite.FilteredInjective

variable {C : Type u} [_root_.CategoryTheory.Category.{v} C] [Abelian C]

namespace property

end property

namespace category

end category

end DecreasingFilteredObject.Finite.FilteredInjective

end CategoryTheory
