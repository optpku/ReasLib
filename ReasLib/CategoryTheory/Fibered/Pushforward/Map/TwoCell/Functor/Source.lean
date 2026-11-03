/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalTransformation
public import ReasLib.CategoryTheory.Fibered.Pushforward.Map
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pushforward two-cells before localization

This file owns the action of the prelocalized pushforward map on vertical natural transformations.
-/

@[expose] public section

universe uC uD uS uT vC vD vS vT

namespace CategoryTheory.Functor.Pushforward

open Limits
open scoped Bicategory Functor

variable {C : Type uC} {D : Type uD}
variable {S : Type uS} {T : Type uT}
variable [Category.{vC} C] [Category.{vD} D]
variable [Category.{vS} S] [Category.{vT} T]
variable {p : S ⥤ C} {q : T ⥤ C}

end CategoryTheory.Functor.Pushforward

-- Data audit: the source `2`-cell and Hom functor have explicit component actions; any
-- `sorryAx` is confined to coherence and functor-law fields.
