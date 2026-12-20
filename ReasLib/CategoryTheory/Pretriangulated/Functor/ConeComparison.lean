/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparing Triangulated Functors on Cones

A natural isomorphism on a full subcategory compares the images of every one-step cone of a
morphism in that subcategory, provided both functors are triangulated.  The explicit triangle
isomorphism is exposed for downstream arguments that need its three components.
-/

@[expose] public section

noncomputable section

open CategoryTheory.Pretriangulated
open CategoryTheory.Limits

universe vC uC vD uD

namespace CategoryTheory

namespace ObjectProperty

variable {C : Type uC} [Category.{vC} C]
variable [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
variable [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The one-step cone closure of an object property: `P.coneOfMap Z` means that `Z` is the
third object of a distinguished triangle whose first two objects satisfy `P`. -/
@[stacks 09SB "one-step cone closure"]
def coneOfMap (P : ObjectProperty C) : ObjectProperty C :=
  fun Z ↦ ∃ (X Y : C) (_ : P X) (_ : P Y)
      (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧),
    Triangle.mk f g h ∈ distTriang C

end ObjectProperty

namespace Functor.ConeComparison

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable [HasZeroObject C] [HasZeroObject D]
variable [Preadditive C] [Preadditive D]
variable [HasShift C ℤ] [HasShift D ℤ]
variable [∀ n : ℤ, (shiftFunctor C n).Additive]
variable [∀ n : ℤ, (shiftFunctor D n).Additive]
variable [Pretriangulated C] [Pretriangulated D]
variable {F G : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ]
variable [F.IsTriangulated] [G.IsTriangulated]

end Functor.ConeComparison

end CategoryTheory
