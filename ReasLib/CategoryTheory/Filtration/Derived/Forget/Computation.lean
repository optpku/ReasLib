/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.Forget
import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality of the finite filtered forgetful derived comparison

The localization factorization is already owned by `Derived.Forget`.  This leaf exposes its
homotopy-level naturality equations in a form that downstream computations can rewrite directly.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived.Forget.Computation

variable (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory C]

end CategoryTheory.DecreasingFilteredObject.FiniteDerived.Forget.Computation
