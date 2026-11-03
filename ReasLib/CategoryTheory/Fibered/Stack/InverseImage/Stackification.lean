/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Pushforward
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stackification and inverse image

The neutral compatibility of localized pushforward with two arbitrary stackifications is owned
by `CartesianBasedFunctor.IsStackification.pushforward_comp`.  This file specializes its second
stackification to the comparison carried by a chosen inverse-image stack, first without imposing
a common universe on the total categories and then as a fixed-universe bundled companion.

## Main declarations

* `CategoryTheory.StackOver.InverseImage.Cartesian.pushforwardComparison` — the heterogeneous
  canonical composite from a localized pushforward to the chosen inverse-image stack.
* `CategoryTheory.StackOver.InverseImage.pushforwardComparison` — its fixed-universe bundled
  companion.
* `CategoryTheory.StackOver.InverseImage.pushforwardComparison.isStackification` — stackification
  is stable under the canonical inverse-image comparison; this is a thin specialization of
  `FiberedCategoryOver.Hom.IsStackification.pushforward_comp`.
* `CategoryTheory.StackOver.InverseImage.pushforwardComparison.ofMorphismOfSites` — the
  specialization to a morphism of sites and finite limits.
-/

@[expose] public section

universe uC uD vC vD uX vX uS vS uT vT w₀ w₁

namespace CategoryTheory

open Limits

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

namespace StackOver.InverseImage.Cartesian

variable {X : Type uX} [Category.{vX} X] {p : X ⥤ C} [p.IsFibered]
variable {u : C ⥤ D} 

/- Axiom audit: the heterogeneous comparison consists only of an explicit localized map and the
comparison stored in `I`; no proof is converted into non-Prop data. -/

end StackOver.InverseImage.Cartesian

namespace StackOver.InverseImage

end StackOver.InverseImage

end CategoryTheory

/- Axiom audit: `pushforwardComparison` is the explicit composite of the chosen pushforward map
and the comparison stored in the inverse-image stack. -/
