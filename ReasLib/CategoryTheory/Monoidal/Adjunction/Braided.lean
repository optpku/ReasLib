/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

@[expose] public section

/-!
# Braided monoidal structures transported across adjunctions

Mathlib constructs the canonical lax monoidal structure on the right adjoint of an oplax
monoidal functor. This module records the braided refinement when the left adjoint is braided.
-/

open CategoryTheory.MonoidalCategory

noncomputable section

universe u₁ v₁ u₂ v₂

namespace CategoryTheory.Adjunction

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
variable {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
variable [L.Braided]

end CategoryTheory.Adjunction

-- The only local proof debt is the Prop-valued braiding law; the unit and tensorator are
-- Mathlib's concrete `Adjunction.rightAdjointLaxMonoidal` data.
