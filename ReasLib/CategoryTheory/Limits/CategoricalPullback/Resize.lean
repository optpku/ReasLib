/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Resize.Universal

/-!
# Universe resizing and the actual universal witnesses for categorical pullbacks

The original public bilimit criterion is supplied in both directions by explicit comparison
functors and natural isomorphisms. The canonical resized square is owned by `Resize.Basic`;
the concrete lifting and comparison inverse constructions are owned by `Resize.Universal`.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe vA uA vB uB vC uC vX uX

namespace CategoryTheory.Limits.CategoricalPullback.CatCommSqOver

variable {A : Type uA} [Category.{vA} A]
variable {B : Type uB} [Category.{vB} B]
variable {C : Type uC} [Category.{vC} C]
variable {X : Type uX} [Category.{vX} X]
variable {F : A ⥤ C} {G : B ⥤ C}

namespace Resized

end Resized

namespace Resized

variable {A B C X : Type (max uA vA)} [Category.{vA} A] [Category.{vA} B]
variable [Category.{vA} C] [Category.{vA} X]
variable {F : A ⥤ C} {G : B ⥤ C}

end Resized

end CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
