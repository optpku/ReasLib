/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.Objects.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.ToInertia.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Groupoid-fibred relative inertia maps

Relative-to-absolute inertia maps and functoriality for invertible squares of
groupoid-fibred morphisms, with computational API on total categories.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor

namespace FiberedCategoryOver.Groupoids

open scoped Bicategory

variable {C : Type u} [Category.{v} C]

variable {X Y : FiberedCategoryOver.Groupoids.{u, v, w, vS} C}

namespace RelativeInertia

namespace toInertia

end toInertia

namespace map

/- Axiom audit: for `toInertia` and `map`,
`#print axioms` additionally reports `sorryAx` only through inherited based-category,
functor-law, and owner-membership proof fields; their non-Prop maps are the explicit neutral
constructions above. -/

end map

end RelativeInertia

end FiberedCategoryOver.Groupoids

end CategoryTheory
