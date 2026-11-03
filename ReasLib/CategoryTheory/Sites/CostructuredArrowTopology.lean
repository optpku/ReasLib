/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.CoverPreserving

/-!
# Topology on costructured arrow categories

For a functor `u : C ⥤ D`, an object `V : D`, and a Grothendieck topology `J` on `C`,
the costructured arrow category `CostructuredArrow u V` inherits a topology whose covers
are detected by pushforward along the projection to `C`.

This generalizes the restricted topology to the comma category setting.
-/

@[expose] public section

open CategoryTheory Limits

universe u₁ u₂ v₁ v₂

noncomputable section

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable (J : GrothendieckTopology C) (u : C ⥤ D) (V : D)

namespace cocontinuousOverTopology

end cocontinuousOverTopology

end CategoryTheory
