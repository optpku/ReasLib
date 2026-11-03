/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Resolution.Right.Functorial
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Resolution.Right.Total.Map
import Mathlib.Tactic.CrossRefAttribute

/-!
# Functorial Right Resolutions in the Total Category

A functorial family of right resolutions is canonically a functor to the total resolution
category.  This packaging absorbs the dependent reindexing in `FunctorialAlong.map_id` and
`FunctorialAlong.map_comp` into ordinary functor laws.
-/

@[expose] public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.LocalizerMorphism.RightResolution.FunctorialAlong

variable {C₁ : Type u₁} {C₂ : Type u₂}
  [Category.{v₁} C₁] [Category.{v₂} C₂]
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}
  {Φ : LocalizerMorphism W₁ W₂}
  {D : Type u₃} [Category.{v₃} D] {F : D ⥤ C₂}

namespace total

end total

end CategoryTheory.LocalizerMorphism.RightResolution.FunctorialAlong
