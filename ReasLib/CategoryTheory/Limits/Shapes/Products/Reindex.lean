/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Reindexing constant products

For a fixed indexing type, taking a product of copies of an object is functorial in that object.
A function of indexing types induces the contravariant reindexing natural transformation.  This
is the categorical product-projection API used by finite coskeleton calculations.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w' w v u

namespace CategoryTheory.Limits.Power

variable {C : Type u} [Category.{v} C]

/-- Apply a morphism to every factor of a constant product. -/
noncomputable def map (S : Type w) [HasProductsOfShape S C]
    {X Y : C} (f : X ⟶ Y) :
    (∏ᶜ fun _ : S ↦ X) ⟶ (∏ᶜ fun _ : S ↦ Y) :=
  Pi.map (fun _ ↦ f)

end CategoryTheory.Limits.Power
