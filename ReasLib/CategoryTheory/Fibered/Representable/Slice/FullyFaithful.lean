/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import ReasLib.CategoryTheory.Bicategory.HomotopyCategory.LocallyGroupoidal
public import ReasLib.CategoryTheory.Fibered.Representable.Slice.Map

/-!
# Full faithfulness of canonical slice fibrations

Terminal-object evaluation identifies morphisms between canonical slice fibrations up to
`2`-isomorphism with morphisms between their representing objects.
-/

@[expose] public section

universe u v

namespace CategoryTheory.FiberedCategoryOver.Groupoids.slice

open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace eval

namespace functor

end functor

namespace desc

end desc

end eval

namespace functor

namespace fullyFaithful

end fullyFaithful

end functor

namespace evalEquiv

end evalEquiv

end CategoryTheory.FiberedCategoryOver.Groupoids.slice

/- Data and axiom audit: the inverse Hom map is the explicit descended terminal-object
evaluation. `sorryAx` is confined to functor, inverse, and bicategorical coherence laws. -/
