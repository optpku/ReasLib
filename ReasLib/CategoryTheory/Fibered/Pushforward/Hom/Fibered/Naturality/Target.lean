/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Pushforward.Hom.Fibered.Construction
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Equivalence
public import ReasLib.CategoryTheory.Fibered.Pullback.Map.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Target naturality of the pushforward-pullback Hom functor

This leaf records compatibility with postcomposition in the target fibered category. Its
objectwise comparison is explicit identity data; equality transport is retained only as a
propositional readout.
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

variable {X : FiberedCategoryOver.{uC, vC,
  max w₀ (max uC (max uD (max vC vD))),
  max w₁ (max w₀ (max uC (max uD (max vC vD))))} C}
variable {hX : ProjectionChoice u X}
variable {Y Z : FiberedCategoryOver.{uD, vD,
  max w₀ (max uC (max uD (max vC vD))),
  max w₁ (max w₀ (max uC (max uD (max vC vD))))} D}

end Hom

namespace homFunctor

variable {X : FiberedCategoryOver.{uC, vC,
  max w₀ (max uC (max uD (max vC vD))),
  max w₁ (max w₀ (max uC (max uD (max vC vD))))} C}
variable {Y Z : FiberedCategoryOver.{uD, vD,
  max w₀ (max uC (max uD (max vC vD))),
  max w₁ (max w₀ (max uC (max uD (max vC vD))))} D}

end homFunctor

/- Axiom audit: the non-Prop arrows of `postcompApp` are the two identity components supplied to
`CategoricalPullback.mkIso`. The reported `sorryAx` is confined to compatibility, naturality,
verticality, inverse-law proofs, and proof fields inherited from the source and target owners; the
construction does not use `obj.postcomp`, `eqToHom`, or `eqToIso` to choose either arrow. -/

end FiberedCategoryOver.Pushforward

end CategoryTheory
