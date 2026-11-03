/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Comma.Computation
public import ReasLib.CategoryTheory.MorphismProperty.Localization.Denominator.Comma

/-!
# Comparing denominator and localization comma functors

The ordinary denominator functors and the localization comma functors induced by a localizer
morphism commute up to canonical natural isomorphism.  These isomorphisms are the bridge used to
transport finality, essential constancy, and pointwise (co)limit formulas without unfolding the
localization comparison square.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.LocalizerMorphism

variable {C₁ : Type u₁} {C₂ : Type u₂}
  [Category.{v₁} C₁] [Category.{v₂} C₂]
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}

namespace targetDenominators

end targetDenominators

namespace sourceDenominators

end sourceDenominators

end CategoryTheory.LocalizerMorphism
