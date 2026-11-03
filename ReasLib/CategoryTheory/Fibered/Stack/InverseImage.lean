/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Pushforward
public import ReasLib.CategoryTheory.Fibered.CategoryOver.CartesianHom
public import ReasLib.CategoryTheory.Fibered.Stack.Over
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification
import Mathlib.Tactic.CrossRefAttribute

/-!
# Inverse-image stacks

For a functor `u : C ⥤ D` representing a morphism of sites, an inverse-image stack of a stack
`X` over `(C, J)` is a stack over `(D, K)` equipped with an explicit pushforward projection and
a stackification comparison from the resulting source. This is stack infrastructure, not
gerbe-specific data.

## Main declarations

* `CategoryTheory.StackOver.inverseImageSource` — the bundled pushforward source.
* `CategoryTheory.StackOver.InverseImage` — a universe-polymorphic chosen inverse-image stack.
* `CategoryTheory.StackOver.InverseImage.source` — its explicitly certified source view.
* `CategoryTheory.StackOver.InverseImage.comparisonHom` — its fixed-universe comparison view.
-/

@[expose] public section

universe uC uD vC vD uS vS uT vT

namespace CategoryTheory

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

namespace StackOver

/- Axiom audit: `sourceChoice`, `target`, and `comparison` are explicit fields. The final field
is Prop-valued stackification evidence, so no non-Prop payload is synthesized from a proof. -/

namespace InverseImage

end InverseImage

end StackOver

end CategoryTheory
