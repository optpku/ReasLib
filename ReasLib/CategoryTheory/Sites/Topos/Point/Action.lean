/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Functor.TypeValuedFlat
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import ReasLib.CategoryTheory.Sites.Action.JointlySurjective
public import ReasLib.CategoryTheory.Sites.Action.LeftRegular

/-!
# The forgetful point of the jointly-surjective action site

This module provides the canonical point of the jointly-surjective site on `G`-actions.  The
elementary left-regular action constructions are owned separately by `Action.LeftRegular`.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u v

namespace Action

noncomputable section

variable (G : Type u) [Monoid G]

/-- The distinguished left-regular element in the category of elements of the forgetful
functor on `G`-sets. -/
noncomputable abbrev forgetElementsBase : (Action.forget (Type u) G).Elements :=
  (Action.forget (Type u) G).elementsMk (Action.leftRegular G) ((1 : G) : G)

/-- The opposite of the left-regular generator in the opposite element category. -/
noncomputable abbrev forgetElementsBaseTerminalObj :
    (Action.forget (Type u) G).Elementsᵒᵖ :=
  op (forgetElementsBase G)

end

end Action
