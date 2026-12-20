/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic

/-!
# The Yoneda cup product on Ext

In an abelian category with Ext groups, `cupProduct` takes a class from
`Ext G H i` and a class from `Ext F G j`. It composes them in Yoneda order
from `F` through `G` to `H` and places the result in `Ext F H (i + j)`.
`cupProductHom` packages the same operation as a map additive in each
variable.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v u

namespace CategoryTheory.Abelian.Ext

/-- The source-order Yoneda cup product in the Ext groups of an abelian category. -/
noncomputable def cupProduct {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    {F G H : C} {i j : ℕ}
    (α : Ext G H i) (β : Ext F G j) :
    Ext F H (i + j) :=
  β.comp α (Nat.add_comm j i)

/-- The additive bilinear map underlying the source-order Yoneda cup product. -/
noncomputable def cupProductHom {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    (F G H : C) (i j : ℕ) :
    Ext G H i →+ Ext F G j →+ Ext F H (i + j) :=
  (bilinearComp F G H j i (i + j) (Nat.add_comm j i)).flip

end CategoryTheory.Abelian.Ext
