/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# Reassociation along the left projection of a categorical pullback

Explicit forward and inverse functors for `K ⊡ (π₁ F G) ≌ (K ⋙ F) ⊡ G`, together with
their projection comparison isomorphisms.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open scoped CategoricalPullback

namespace CategoryTheory

universe vA' vA vB vD
universe uA' uA uB uD

namespace Limits.CategoricalPullback

variable {A₀' : Type uA'} [Category.{vA'} A₀']
variable {A₀ : Type uA} [Category.{vA} A₀]
variable {B₀ : Type uB} [Category.{vB} B₀]
variable {D₀ : Type uD} [Category.{vD} D₀]

namespace LeftProjection

/- `CategoricalPullback.functorEquiv` classifies one cospan cone and
`CatCospanTransform.associator` reassociates cospan transformations; neither has these two nested
pullback models as endpoints. This explicit normalization is therefore the reusable owner. -/

section Implementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace forward.Implementation

end forward.Implementation

namespace forward

namespace Implementation

end Implementation

end forward

namespace inverse.Implementation

end inverse.Implementation

namespace inverse

namespace Implementation

end Implementation

end inverse

end Implementation

end LeftProjection

end Limits.CategoricalPullback

end CategoryTheory
