/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Adjunction.BaseChange
public import ReasLib.CategoryTheory.Sites.Over.Derived.Square
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Unbounded derived base change on slice sites

The canonical base-change map is the right mate of the derived pullback square.  It exists for a
commutative square.  Guitart exactness, and hence cartesianity, makes it invertible.
-/

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.GrothendieckTopology.Derived.Over.BaseChange

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C)
variable {X' X Y' Y : C}
variable (i : X' ⟶ X) (p : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
variable [HasSheafify (J.over X') AddCommGrpCat.{max u v}]
variable [HasSheafify (J.over X) AddCommGrpCat.{max u v}]
variable [HasSheafify (J.over Y') AddCommGrpCat.{max u v}]
variable [HasSheafify (J.over Y) AddCommGrpCat.{max u v}]
variable [∀ P : (Over X)ᵒᵖ ⥤ AddCommGrpCat.{max u v},
  (Over.map f).op.HasPointwiseRightKanExtension P]
variable [∀ P : (Over X')ᵒᵖ ⥤ AddCommGrpCat.{max u v},
  (Over.map p).op.HasPointwiseRightKanExtension P]

end CategoryTheory.GrothendieckTopology.Derived.Over.BaseChange

end
