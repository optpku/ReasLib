/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.ProductSlice.RightVertical.Basic
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Equivalences.Legs
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Diagonal.Computations.Diagonal
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Diagonal.Computations.Comparison
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Diagonal.Equivalence
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Diagonal.ComparisonConstruction
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Equivalences.LeftDomain.Computations
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Equivalences.QuasiInverse
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Equivalences.Swap
public import ReasLib.CategoryTheory.Functor.OverIso

/-!
# Product-slice diagonal comparison

This file owns the explicit chain of over-base equivalences behind the product-slice diagonal
comparison. The equivalence instance and its selected inverse are kept in `Diagonal.Equivalence`.
-/

@[expose] public section

universe vC vXS uC uXS

namespace CategoryTheory

open CategoryTheory.Limits CategoryTheory.Limits.CategoricalPullback
open scoped CategoricalPullback

namespace Limits.CategoricalPullback.ProductSlice

section RightVertical

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

variable {C : Type uC} [Category.{vC} C] [Limits.HasBinaryProducts C]
variable {XS : Type uXS} [Category.{vXS} XS]
variable {U V : C} {gU : Over U ⥤ XS} {gV : Over V ⥤ XS} {xp : XS ⥤ C}

namespace Diagonal.Implementation

end Diagonal.Implementation

namespace Diagonal.Implementation

/-- The canonical swap of `gV ⊡ gU`, regarded over the first projection to the `U`-slice base. -/
private noncomputable def swapStep :
    Functor.OverIso (π₂ gV gU ⋙ Over.forget U)
      (π₁ gU gV ⋙ Over.forget U) :=
  Functor.OverIso.mk (CategoricalPullback.swap gV gU) (Iso.refl _)

end Diagonal.Implementation

end RightVertical

end Limits.CategoricalPullback.ProductSlice

end CategoryTheory
