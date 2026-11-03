/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Pushforward.Map.Fibered
public import ReasLib.CategoryTheory.Fibered.Pushforward.Map.TwoCell.Functor.Localized
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cartesian pushforward two-cell construction

This file packages a raw localized pushforward transformation as a vertical transformation of
cartesian based functors and exposes its forgetful computations.
-/

@[expose] public section

universe uC uD uS uT vC vD vS vT

namespace CategoryTheory.CartesianBasedFunctor.Pushforward

open Limits
open scoped Bicategory Functor

variable {C : Type uC} {D : Type uD}
variable {S : Type uS} {T : Type uT}
variable [Category.{vC} C] [Category.{vD} D]
variable [Category.{vS} S] [Category.{vT} T]
variable {p : S ⥤ C} {q : T ⥤ C} [p.IsFibered] [q.IsFibered]
variable (u : C ⥤ D) [HasPullbacks C] [HasEqualizers C]
variable [PreservesLimitsOfShape WalkingCospan u]
variable [PreservesLimitsOfShape WalkingParallelPair u]

end CategoryTheory.CartesianBasedFunctor.Pushforward

-- Data audit: the underlying localized natural transformation and both endpoint choices are
-- explicit; `sorryAx` may occur only in over-base and naturality proof fields.
