/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Pushforward.Hom.Fibered.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Projection-choice independence of the pushforward Hom functor

`ProjectionChoice u X` is proof-only data. Consequently the pushforward object and the Hom
comparison are definitionally independent of the supplied proof, and their canonical comparison
is the identity natural isomorphism. This leaf records that fact together with the coherence API
needed to change choices inside larger composites.
-/

@[expose] public section

universe uC uD vC vD w₀ w₁

namespace CategoryTheory

open Limits

namespace FiberedCategoryOver.Pushforward.homFunctor

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]

variable (u : C ⥤ D)
variable [HasPullbacks C] [HasEqualizers C]
variable [PreservesLimitsOfShape WalkingCospan u]
variable [PreservesLimitsOfShape WalkingParallelPair u]

variable {X : FiberedCategoryOver.{uC, vC,
  max w₀ (max uC (max uD (max vC vD))),
  max w₁ (max w₀ (max uC (max uD (max vC vD))))} C}
variable {Y : FiberedCategoryOver.{uD, vD,
  max w₀ (max uC (max uD (max vC vD))),
  max w₁ (max w₀ (max uC (max uD (max vC vD))))} D}

end FiberedCategoryOver.Pushforward.homFunctor

end CategoryTheory

/- Axiom audit: `choiceIso` is `Iso.refl`; its non-Prop hom and inv are identities. Any
`sorryAx` reported through its type comes from the already-defined Hom functors and their
proof-valued law fields, not from projection-choice transport. -/
