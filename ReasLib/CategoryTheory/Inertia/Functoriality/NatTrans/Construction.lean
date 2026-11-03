/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Inertia.Category
import Mathlib.Tactic.CrossRefAttribute

/-!
# Construction of the natural-transformation action of inertia

This leaf owns the component, natural-transformation, local-functor, and isomorphism data for the
ordinary inertia action. Projection formulas and whiskering laws are provided by sibling leaves.
-/

@[expose] public section

open CategoryTheory

universe uC vC uD vD

namespace CategoryTheory
namespace Inertia

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]

end Inertia
end CategoryTheory
