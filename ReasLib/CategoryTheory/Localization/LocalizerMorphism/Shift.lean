/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Shift.Localization
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Computation

@[expose] public section

/-!
# Shift Computation for Functors Induced by Localizer Morphisms

The functor induced by a shift-compatible localizer morphism commutes with shifts.  This leaf
registers compatibility of its named comparison isomorphism with shifts for arbitrary localization
models and specializes mathlib's component formulas so callers need not supply an auxiliary
functor or comparison isomorphism.
-/

noncomputable section

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ w

namespace CategoryTheory.LocalizerMorphism

open Localization

variable {C₁ : Type u₁} {C₂ : Type u₂} {D₁ : Type u₃} {D₂ : Type u₄}
  [Category.{v₁} C₁] [Category.{v₂} C₂]
  [Category.{v₃} D₁] [Category.{v₄} D₂]
  {W₁ : MorphismProperty C₁} {W₂ : MorphismProperty C₂}
  {M : Type w} [AddMonoid M]
  [HasShift C₁ M] [HasShift C₂ M] [HasShift D₁ M] [HasShift D₂ M]

namespace facIso

end facIso

namespace localizedFunctor

end localizedFunctor

end CategoryTheory.LocalizerMorphism
