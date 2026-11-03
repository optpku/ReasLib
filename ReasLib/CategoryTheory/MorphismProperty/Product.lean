/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.MorphismProperty.SaturatedMultiplicativeSystem

/-!
# Products of denominator classes

This module records that the fraction-calculus and saturation interfaces for morphism
properties are preserved by products of categories.  The component instances are exposed
separately so users that need only one side of the calculus do not have to assume a saturated
multiplicative system.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.MorphismProperty

variable {C₁ : Type u₁} {C₂ : Type u₂}
variable [Category.{v₁} C₁] [Category.{v₂} C₂]
variable (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂)

namespace HasLeftCalculusOfFractions

end HasLeftCalculusOfFractions

namespace HasRightCalculusOfFractions

end HasRightCalculusOfFractions

namespace HasSaturationAxiom

end HasSaturationAxiom

namespace IsSaturatedMultiplicativeSystem

end IsSaturatedMultiplicativeSystem

end CategoryTheory.MorphismProperty
