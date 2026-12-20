/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Constructions.Filtered

/-!
# Products as limits of finite subproducts

This file gives the finite-subproducts limiting cone using only finite products
and the chosen product of the indexed family.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.Limits.ProductsFromFiniteCofiltered

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
variable {α : Type v}

/-- The morphism from a cone over the finite subproducts to the product, obtained
by using its legs at singleton finite subsets. -/
noncomputable def finiteSubproductsConeLift (f : α → C) [HasProduct f]
    (s : Cone (liftToFinsetObj (Discrete.functor f))) :
    s.pt ⟶ (finiteSubproductsCone f).pt :=
  Pi.lift fun j =>
    s.π.app (Opposite.op ({Discrete.mk j} : Finset (Discrete α))) ≫
      (Pi.π (fun x : ({Discrete.mk j} : Finset (Discrete α)) => f x.1.as)
        (⟨Discrete.mk j, by simp⟩ : ({Discrete.mk j} : Finset (Discrete α))) :
          (∏ᶜ fun x : ({Discrete.mk j} : Finset (Discrete α)) => f x.1.as) ⟶ f j)

end CategoryTheory.Limits.ProductsFromFiniteCofiltered
