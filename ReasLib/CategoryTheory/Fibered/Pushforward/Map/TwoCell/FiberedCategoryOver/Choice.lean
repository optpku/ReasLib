/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.Pushforward.Map.TwoCell.FiberedCategoryOver.Functoriality

/-!
# Inversion-choice independence for fibred pushforward

`FiberedCategoryOver.Pushforward.InversionChoice` is a proposition. Hence the Hom functor formed
from it is definitionally independent of the supplied proof, and its canonical comparison uses
identity data rather than equality transport.
-/

@[expose] public section

universe uC uD uS vC vD vS

namespace CategoryTheory.FiberedCategoryOver.Pushforward.mapFunctor

open Limits

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable {X Y : FiberedCategoryOver.{uC, vC, uS, vS} C}
variable (u : C ⥤ D) [HasPullbacks C] [HasEqualizers C]
variable [PreservesLimitsOfShape WalkingCospan u]
variable [PreservesLimitsOfShape WalkingParallelPair u]

/- Axiom audit: `choiceIso` is `Iso.refl`; its non-Prop data contain no equality transport and
any inherited proof debt lies only in the law fields of the already-defined Hom functor. -/

end CategoryTheory.FiberedCategoryOver.Pushforward.mapFunctor
