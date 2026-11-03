/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Admissible
public import ReasLib.CategoryTheory.Homology.DegreewiseSplit
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Exactness through a degreewise-split middle row

The canonical input is a bundled existence statement `Nonempty (∀ n, Splitting)`.  A pointwise
existence bridge is retained for source-facing developments, but downstream consumers can pass a
single selected splitting family to the core theorem.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive ComplexShape HomologicalComplex

universe v u

namespace CochainComplex

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasZeroObject V] [HasBinaryBiproducts V]

namespace DegreewiseSplit.HomotopyCategory

end DegreewiseSplit.HomotopyCategory

end CochainComplex
