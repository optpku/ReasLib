/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.FiniteNonempty.Preserves
import Mathlib.CategoryTheory.Limits.Constructions.Equalizers
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-!
# Criteria for preserving finite nonempty limits and colimits

This leaf turns the generator presentations by binary (co)products and (co)equalizers or
(co)pullbacks into direct preservation APIs. Constructor theorems assume the relevant limits only
in the source category; target existence is not part of preservation.
-/

@[expose] public section

universe v₁ u₁ v₂ u₂

namespace CategoryTheory.Limits

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]

namespace PreservesFiniteNonemptyLimits.BinaryProducts

end PreservesFiniteNonemptyLimits.BinaryProducts

namespace PreservesFiniteNonemptyColimits.BinaryCoproducts

end PreservesFiniteNonemptyColimits.BinaryCoproducts

end CategoryTheory.Limits
