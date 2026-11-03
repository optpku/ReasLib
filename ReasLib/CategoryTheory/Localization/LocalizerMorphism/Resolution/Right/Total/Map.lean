/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Resolution.Right.Map
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Resolution.Right.Total
import Mathlib.Tactic.CrossRefAttribute

/-!
# Maps and the Total Category of Right Resolutions

This leaf identifies dependent maps of right resolutions with ordinary morphisms in the total
comma-category model.  It is the boundary at which downstream code can stop carrying explicit
reindexing of base morphisms and use ordinary category composition instead.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.LocalizerMorphism.RightResolution

variable {C₁ : Type u₁} {C₂ : Type u₂}
  [Category.{v₁} C₁] [Category.{v₂} C₂]
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}
  {Φ : LocalizerMorphism W₁ W₂}

namespace Map

variable {X Y Z : C₂} {f : X ⟶ Y} {g : Y ⟶ Z}
  {R : Φ.RightResolution X} {S : Φ.RightResolution Y} {T : Φ.RightResolution Z}

end Map

namespace Total

end Total

end CategoryTheory.LocalizerMorphism.RightResolution
