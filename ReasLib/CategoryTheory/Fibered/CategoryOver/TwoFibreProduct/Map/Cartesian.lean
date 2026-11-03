/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoryOver.TwoFibreProduct.Map.Construction
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Cospan.Cartesian
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Cartesian
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cartesian presentation of two-fibre-product maps

This leaf compares the fixed-universe bicategorical map with the heterogeneous explicit
pseudo-pullback owner.  The neutral cospan conversion is owned by
`FiberedCategoryOver.CospanTransform.toCartesian`.
-/

@[expose] public section

universe u v w vB

namespace CategoryTheory

open Bicategory
open scoped Bicategory CategoryTheory.Bicategory.CospanTransform

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.TwoFibreProduct

variable
  {X₁ Y₁ S₁ X₂ Y₂ S₂ :
    FiberedCategoryOver.{u, v, max w (max u (max v vB)), max v vB} C}

end FiberedCategoryOver.TwoFibreProduct

end CategoryTheory
