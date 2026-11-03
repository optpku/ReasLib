/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Pushforward.Map.TwoCell.Functor.Source
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pushforward two-cells after localization

This file owns localization extension of source-level pushforward transformations and the
resulting Hom functor.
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

-- Data audit: localization inversion proofs are explicit inputs to both owners.
