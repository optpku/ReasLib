/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Exhaustive
public import ReasLib.Order.Filtration
public import Mathlib.Order.CompletePartialOrder

/-!
# Lattice Criteria for Filtrations

This leaf identifies exhaustive and separated indexed filtrations with the corresponding
supremum and infimum conditions in the lattice of subobjects.  The statements are indexed by an
arbitrary preorder; the familiar decreasing `ℤ`-filtration case is a specialization.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace IndexedFiltration

variable {I : Type*} [Preorder I] {A : C}

section ZeroObject

variable [HasZeroObject C]

end ZeroObject

end IndexedFiltration

end CategoryTheory
