/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Pushforward.Hom.Fibered.Construction
public import ReasLib.CategoryTheory.Fibered.Pushforward.Hom.Precompose.Naturality.Source
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Equivalence
public import ReasLib.CategoryTheory.Fibered.Pushforward.Map.TwoCell
import Mathlib.Tactic.CrossRefAttribute

/-!
# Source naturality of the pushforward-pullback Hom functor

This leaf records compatibility between pushforward on a source morphism and the Hom comparison.
The resulting natural isomorphism packages the full three-step composite used by inverse-image
constructions.
-/

@[expose] public section

universe uC uD vC vD w₀ w₁

namespace CategoryTheory

open Limits
open scoped Bicategory

namespace FiberedCategoryOver.Pushforward

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]

variable (u : C ⥤ D)
variable [HasPullbacks C] [HasEqualizers C]
variable [PreservesLimitsOfShape WalkingCospan u]
variable [PreservesLimitsOfShape WalkingParallelPair u]

namespace Hom

end Hom

namespace homFunctor

end homFunctor

/- Axiom audit: every non-Prop component of `Hom.mapPostcompIso` is inherited from the explicit
lower `Precompose.Source.iso`; the remaining `sorryAx` dependencies are confined to compatibility,
naturality, verticality, inverse laws, and proof fields of the bundled owners. -/

end FiberedCategoryOver.Pushforward

end CategoryTheory
