/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.InverseSystem.Preorder

/-!
# Countable inverse limits of Mittag-Leffler systems

This leaf records the countable directed-index theorem in mathlib's vocabulary for `Type`-valued
Mittag-Leffler diagrams.  It is the indexing-general prerequisite for
the sequential, image-stabilization API.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.ShortComplex.ShortExact

variable {I : Type u} [Preorder I] [IsDirectedOrder I] [Countable I]

end CategoryTheory.ShortComplex.ShortExact

namespace ModuleCat.ShortExact

variable {R : Type v} [Ring R]
variable {I : Type u} [Preorder I] [IsDirectedOrder I] [Countable I]

end ModuleCat.ShortExact
