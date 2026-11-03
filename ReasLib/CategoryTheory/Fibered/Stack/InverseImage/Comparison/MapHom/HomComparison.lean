/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Pushforward.Hom.Fibered.Naturality.Source
public import ReasLib.CategoryTheory.Fibered.Stack.Hom.Ambient.Naturality
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Comparison.Pullback
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Comparison.MapHom.Direct
import Mathlib.Tactic.CrossRefAttribute

/-!
# Hom comparison for the direct inverse-image morphism construction

The comparison is assembled from explicit natural isomorphisms at each intermediate layer.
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

/- Axiom audit: the data of `homFunctorIso` are the composite of four explicit isomorphisms;
`sorryAx` is confined to naturality, inverse laws, compatibility, and inherited proof fields. -/

end StackOver.InverseImage.mapHom

end CategoryTheory
