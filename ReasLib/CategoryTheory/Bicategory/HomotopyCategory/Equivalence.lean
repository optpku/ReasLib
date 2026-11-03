/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import ReasLib.CategoryTheory.Bicategory.HomotopyCategory.Category
import Mathlib.Tactic.CrossRefAttribute

/-!
# Equivalences in the homotopy category

Bicategorical equivalences become ordinary isomorphisms after homwise `π₀` truncation.
-/

@[expose] public section

universe w v u

namespace CategoryTheory.Bicategory.HomotopyCategory

open scoped Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

namespace isoOfEquivalence

end isoOfEquivalence

namespace isoOfEquivalence

end isoOfEquivalence

end CategoryTheory.Bicategory.HomotopyCategory
