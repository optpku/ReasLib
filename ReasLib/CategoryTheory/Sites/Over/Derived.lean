/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Adjunction.Derived.Bounded
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import ReasLib.CategoryTheory.Sites.Over.Abelian
public import ReasLib.CategoryTheory.Abelian.Injective.RightDerived.Composition
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Bounded-below derived functors on slice sites

For a change of slice base, inverse image is exact and direct image is represented by the
canonical bounded-below total right-derived functor.  The entire API is a specialization of
`CategoryTheory.Adjunction.Derived.Plus`; no topology-comparison data is involved.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace CategoryTheory.GrothendieckTopology.Derived.Over

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C) {X Y : C} (f : X ⟶ Y)
variable [HasInjectiveResolutions
  (Sheaf (J.over X) AddCommGrpCat.{max u v})]
variable [∀ P : (Over X)ᵒᵖ ⥤ AddCommGrpCat.{max u v},
  (Over.map f).op.HasPointwiseRightKanExtension P]

section ContinuousPresentation

end ContinuousPresentation

end CategoryTheory.GrothendieckTopology.Derived.Over

namespace CategoryTheory.GrothendieckTopology.Derived.Over.Plus

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C) {X Y : C} (f : X ⟶ Y)
variable [HasSheafify (J.over X) AddCommGrpCat.{max u v}]
variable [HasSheafify (J.over Y) AddCommGrpCat.{max u v}]
variable [∀ P : (Over X)ᵒᵖ ⥤ AddCommGrpCat.{max u v},
  (Over.map f).op.HasPointwiseRightKanExtension P]

section RightDerived

end RightDerived

end CategoryTheory.GrothendieckTopology.Derived.Over.Plus
