/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.ChosenPullback
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Canonical and mapped chosen pullbacks

This module provides the neutral data-level API for passing between ordinary
chosen pullbacks and the `ChosenPullback` / `ChosenPullback₃` presentation used
by descent data.  It deliberately requires preservation only of the cospans
that occur in a construction.
-/

@[expose] public section

noncomputable section

universe uC uD vC vD

namespace CategoryTheory.Limits

namespace ChosenPullback

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable {X Y U : C} (f : X ⟶ U) (g : Y ⟶ U)

/-- The canonical `ChosenPullback` associated to mathlib's selected pullback of `f` and `g`. -/
noncomputable def ofHasPullback [HasPullback f g] : ChosenPullback f g where
  pullback := CategoryTheory.Limits.pullback f g
  p₁ := CategoryTheory.Limits.pullback.fst f g
  p₂ := CategoryTheory.Limits.pullback.snd f g
  condition := CategoryTheory.Limits.pullback.condition
  isLimit := pullbackIsPullback f g

variable {f g}

/-- The canonical chosen pullback obtained from an ordinary proof argument.
This is the explicit-parameter companion to `ofHasPullback`; it lets callers
reuse a local pullback-existence theorem without installing a temporary
instance. -/
noncomputable def ofHasPullbackProof (h : HasPullback f g) :
    ChosenPullback f g :=
  @ofHasPullback C _ X Y U f g h

end ChosenPullback

namespace ChosenPullback₃

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable {X₁ X₂ X₃ U : C}
variable {f₁ : X₁ ⟶ U} {f₂ : X₂ ⟶ U} {f₃ : X₃ ⟶ U}

/-- The outer-pullback lift needed to assemble a threefold chosen pullback from the pullback of
the two middle projections. Its morphism is explicit; compatibility equations remain the proof
fields of mathlib's `ChosenPullback.LiftStruct`. -/
abbrev MiddleLift
    (h₁₂ : ChosenPullback f₁ f₂) (h₂₃ : ChosenPullback f₂ f₃)
    (h₁₃ : ChosenPullback f₁ f₃) (h : ChosenPullback h₁₂.p₂ h₂₃.p₁) :=
  h₁₃.LiftStruct (h.p₁ ≫ h₁₂.p₁) (h.p₂ ≫ h₂₃.p₂) (h.p₁ ≫ h₁₂.p)

namespace MiddleLift

end MiddleLift

/-- Assemble three pairwise chosen pullbacks into their threefold overlap by pulling back the
two middle projections. -/
def ofMiddle
    (h₁₂ : ChosenPullback f₁ f₂) (h₂₃ : ChosenPullback f₂ f₃)
    (h₁₃ : ChosenPullback f₁ f₃) (h : ChosenPullback h₁₂.p₂ h₂₃.p₁)
    (outerLift : MiddleLift h₁₂ h₂₃ h₁₃ h) :
    ChosenPullback₃ h₁₂ h₂₃ h₁₃ where
  chosenPullback := h
  l := outerLift

variable {h₁₂ : ChosenPullback f₁ f₂} {h₂₃ : ChosenPullback f₂ f₃}
variable {h₁₃ : ChosenPullback f₁ f₃}

end ChosenPullback₃

end CategoryTheory.Limits
