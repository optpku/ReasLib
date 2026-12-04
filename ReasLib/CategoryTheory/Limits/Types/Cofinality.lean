/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

/-!
# Preorder-indexed colimits of types and ordinal cofinality

This module re-exports the category structure on preorders, in which an inequality
gives a morphism, and the construction of colimits in the category of types.
It also exports ordinal cofinality, the least cardinality of a cofinal subset
of the ordinal viewed as an ordered set.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Cardinal
open scoped Cardinal

namespace CategoryTheory.Limits.Types

end CategoryTheory.Limits.Types
