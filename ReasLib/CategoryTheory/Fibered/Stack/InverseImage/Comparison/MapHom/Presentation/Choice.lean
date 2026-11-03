/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Comparison.MapHom.Choice
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Comparison.MapHom.OfHomQuasiInverse.Coherence
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Comparison.MapHom.Presentation
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Comparison.MapHom.Presentation.InversionChoice

/-!
# Choice naturality of inverse-image morphism presentation independence

The comparison between the direct and Hom-quasi-inverse presentations is compatible with changing
either quasi-inverse input or the pushforward inversion proof.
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

end StackOver.InverseImage.mapHom

end CategoryTheory
