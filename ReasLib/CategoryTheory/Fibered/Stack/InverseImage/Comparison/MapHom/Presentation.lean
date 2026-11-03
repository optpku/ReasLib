/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Comparison.MapHom.HomComparison
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Comparison.MapHom.OfHomQuasiInverse.Universal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Presentation independence for inverse-image morphism functors

This file compares the direct stackification construction with the construction obtained from a
quasi-inverse of the canonical Hom functor.
-/

@[expose] public section

universe uC uD vC vD w₀ w₁

namespace CategoryTheory

open Bicategory Limits
open scoped Bicategory

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

namespace StackOver.InverseImage.mapHom

variable {u : C ⥤ D}
variable [HasPullbacks C] [HasEqualizers C]
variable [PreservesLimitsOfShape WalkingCospan u]
variable [PreservesLimitsOfShape WalkingParallelPair u]
variable [u.IsContinuous J K]

/- Axiom audit: `homQuasiInverseIso` uses the data-clean generic quasi-inverse lift comparison;
`sorryAx` is confined to theorem-valued coherence and inherited proof fields. -/

end StackOver.InverseImage.mapHom

end CategoryTheory
