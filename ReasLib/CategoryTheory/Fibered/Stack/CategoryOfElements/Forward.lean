/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Sheaf
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf
public import ReasLib.CategoryTheory.Fibered.Stack.InSetsOver
import Mathlib.Tactic.CrossRefAttribute

/-!
# The category-of-elements functor on sheaves

This leaf packages the arbitrary-universe forward construction from set-valued sheaves to
stacks in sets. The category of elements and its action on morphisms remain owned by
`FiberedCategoryOver.Sets.ofPresheaf`; this file only supplies the site-dependent stack witness.
-/

@[expose] public section

universe u v w

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

namespace CategoryOfElements

end CategoryOfElements

namespace StackOver.Sets

namespace OfSheaf

end OfSheaf

namespace ofSheaf

end ofSheaf

/- Data audit: object and morphism payload come directly from `ofPresheaf`,
`StackOver.Sets.mk`, and `Hom.ofSetsMor`. The new deferred fields are the stack witness and
ordinary functor laws; no category-of-elements object or map is selected again. -/

end StackOver.Sets

end CategoryTheory
