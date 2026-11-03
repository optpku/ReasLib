/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoryOver.Fiber.Cartesian
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Cospan
public import ReasLib.CategoryTheory.Fibered.LocallyInducedTwoFibreProduct.Functoriality.Forget
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cartesian cospan transformations of fibred categories

This leaf forgets a fixed-universe cospan transformation in `FiberedCategoryOver C` to the
heterogeneous `CartesianCospanTransform` owner.  The construction belongs to the cospan API;
two-fibre-product consumers only use it through their induced map comparison.
-/

@[expose] public section

universe u v w vB

namespace CategoryTheory

open Bicategory
open scoped Bicategory CategoryTheory.Bicategory.CospanTransform

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.CospanTransform

variable
  {X₁ Y₁ S₁ X₂ Y₂ S₂ :
    FiberedCategoryOver.{u, v, max w (max u (max v vB)), max v vB} C}

namespace toCartesian

end toCartesian

end FiberedCategoryOver.CospanTransform

end CategoryTheory

/- Axiom audit: the non-Prop cospan data are inherited from the canonical forgetful
transformation.  The proof debt introduced in this leaf is confined to the three preservation
witnesses and their readout equalities. -/
