/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.BeckChevalley

/-!
# Base change on slice sites

A commutative square in a site induces a Beck-Chevalley transformation between the associated
direct-image and inverse-image functors on sheaves.  For a cartesian square this transformation
is invertible.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v u

namespace CategoryTheory.GrothendieckTopology.Over.BaseChange

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C)
variable {X' X Y' Y : C}
variable (i : X' ⟶ X) (p : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
variable [Functor.IsCocontinuous (Over.map f) (J.over X) (J.over Y)]
variable [Functor.IsCocontinuous (Over.map p) (J.over X') (J.over Y')]
variable [Functor.IsContinuous (Over.map g) (J.over Y') (J.over Y)]
variable [Functor.IsContinuous (Over.map i) (J.over X') (J.over X)]
variable [∀ F : (CategoryTheory.Over X')ᵒᵖ ⥤ Type w,
  (Over.map p).op.HasPointwiseRightKanExtension F]
variable [∀ F : (CategoryTheory.Over X)ᵒᵖ ⥤ Type w,
  (Over.map f).op.HasPointwiseRightKanExtension F]
variable [HasWeakSheafify (J.over X') (Type w)]
variable [HasWeakSheafify (J.over X) (Type w)]

end CategoryTheory.GrothendieckTopology.Over.BaseChange

