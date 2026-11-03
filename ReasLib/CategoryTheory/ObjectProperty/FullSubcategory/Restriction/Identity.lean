/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Naturality
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Identity comparison for full-subcategory restriction

The identity functor preserves every object property, and its restriction is
canonically isomorphic to the identity of the corresponding full subcategory.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CategoryTheory.ObjectProperty.FullSubcategory.restrict

variable {C : Type u} [Category.{v} C]

end CategoryTheory.ObjectProperty.FullSubcategory.restrict
