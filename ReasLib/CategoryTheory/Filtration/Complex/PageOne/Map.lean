/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.PageOne
public import ReasLib.CategoryTheory.Filtration.Complex.PageOne.Preadditive
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Computation for the boundary-model first-page functor

This leaf records the additive computations for the explicit first-page map and its bidegree
components. The boundary construction and its comparison theorems remain in `PageOne.lean`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.Page.One

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {K L : FilteredComplex C}

end CategoryTheory.FilteredComplex.Page.One
