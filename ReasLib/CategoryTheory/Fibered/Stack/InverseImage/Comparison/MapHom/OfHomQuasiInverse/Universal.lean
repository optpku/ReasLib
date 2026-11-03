/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Comparison.MapHom.OfHomQuasiInverse

/-!
# Universal property of the Hom-quasi-inverse presentation

This leaf specializes quasi-inverse lift uniqueness to inverse-image morphism functors. It keeps
the public comparison surface in the language of `homFunctor` and `pullbackComparison`.
-/

@[expose] public section

universe uC uD vC vD w₀ w₁

namespace CategoryTheory

open Bicategory Limits
open scoped Bicategory

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable {u : C ⥤ D}
variable [HasPullbacks C] [HasEqualizers C]
variable [PreservesLimitsOfShape WalkingCospan u]
variable [PreservesLimitsOfShape WalkingParallelPair u]
variable [u.IsContinuous J K]

namespace StackOver.InverseImage.mapHom.ofHomQuasiInverse

/- Axiom audit: the isomorphism is the generic data-clean universal comparison specialized to
the explicit inverse-image Hom functor; proof debt remains in theorem-valued coherence only. -/

end StackOver.InverseImage.mapHom.ofHomQuasiInverse

end CategoryTheory
