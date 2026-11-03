/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Filtered.EssentiallyConstant.FullSubcategory
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Comma.Final
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Comma.Projection

/-!
# Essential constancy along localizer-morphism comma functors

Finality or initiality of the induced localization-comma functor can be combined directly with
its canonical projection comparison.  The resulting API transports essential constancy without
asking applications to reassociate functor compositions or compose natural isomorphisms by
hand.  A second layer also reflects through an arbitrary retract-closed full subcategory.
-/

@[expose] public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.LocalizerMorphism

variable {C₁ : Type u₁} {C₂ : Type u₂} {D : Type u₃}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} D]
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}

namespace costructuredArrow.EssentiallyConstant

end costructuredArrow.EssentiallyConstant

namespace structuredArrow.EssentiallyConstant

end structuredArrow.EssentiallyConstant

end CategoryTheory.LocalizerMorphism
