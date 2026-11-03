/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Order.DirectLimit.Tail
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Filtered tail preorders

This leaf records the categorical filteredness of an upper tail of a directed
preorder.  It is the categorical form of the canonical order restriction in
`Set.Ici.isDirectedOrder`.
-/

@[expose] public section

open CategoryTheory

universe u

namespace Set.Ici

variable {I : Type u} [Preorder I]

end Set.Ici

namespace Set.Ici.Adjoin

variable {I : Type u} [Preorder I]

end Set.Ici.Adjoin
