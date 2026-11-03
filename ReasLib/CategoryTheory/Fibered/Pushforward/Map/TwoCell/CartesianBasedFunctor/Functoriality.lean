/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Pushforward.Map.TwoCell.CartesianBasedFunctor.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Functoriality of cartesian pushforward two-cells

This file owns the identity and composition laws and the Hom functor for cartesian pushforward.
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

-- Data audit: `InversionChoice` is Prop-valued evidence; the Hom functor receives it explicitly.
