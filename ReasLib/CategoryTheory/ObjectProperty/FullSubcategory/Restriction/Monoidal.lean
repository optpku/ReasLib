/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Monoidal functors restricted to full subcategories

A strong monoidal functor carrying one monoidal object property into another restricts to a
strong monoidal functor between the corresponding full subcategories. The tensorator data are
the ambient tensorators; only their property-insensitive coherence is lifted.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.ObjectProperty.FullSubcategory.restrict

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
variable {P : ObjectProperty C} {Q : ObjectProperty D}
variable [P.IsMonoidal] [Q.IsMonoidal]
variable (F : C ⥤ D) [F.Monoidal]
variable (hF : P ≤ Q.inverseImage F)

/-- The ambient unit isomorphism lifted to the two full monoidal subcategories. -/
@[stacks 001D "unit comparison for a restricted monoidal functor"]
def unitIso :
    𝟙_ Q.FullSubcategory ≅ (restrict F hF).obj (𝟙_ P.FullSubcategory) :=
  Q.isoMk (Functor.Monoidal.εIso F)

/-- The ambient tensorator lifted to the two full monoidal subcategories. -/
@[stacks 001D "tensor comparison for a restricted monoidal functor"]
def tensorIso (X Y : P.FullSubcategory) :
    (restrict F hF).obj X ⊗ (restrict F hF).obj Y ≅
      (restrict F hF).obj (X ⊗ Y) :=
  Q.isoMk (Functor.Monoidal.μIso F X.obj Y.obj)

end CategoryTheory.ObjectProperty.FullSubcategory.restrict
