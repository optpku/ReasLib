/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Adjunction.Derived.Unbounded
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import ReasLib.CategoryTheory.Sites.Over.Abelian
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Unbounded derived functors on slice sites

For a change of slice base, inverse image on abelian sheaves is exact and therefore acts directly
on unbounded derived categories.  Its right adjoint is represented by the canonical K-injective
total right-derived direct image.  Squares and base-change maps are layered in the separate
`Derived.Square` and `Derived.BaseChange` leaves.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory.GrothendieckTopology.Derived.Over

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C) {X Y : C} (f : X ⟶ Y)
variable [HasSheafify (J.over X) AddCommGrpCat.{max u v}]
variable [HasSheafify (J.over Y) AddCommGrpCat.{max u v}]

section Pushforward

variable [∀ P : (Over X)ᵒᵖ ⥤ AddCommGrpCat.{max u v},
  (Over.map f).op.HasPointwiseRightKanExtension P]

end Pushforward

end CategoryTheory.GrothendieckTopology.Derived.Over

end
