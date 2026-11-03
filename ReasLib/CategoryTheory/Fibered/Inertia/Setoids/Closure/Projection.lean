/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.InSetoids
public import ReasLib.CategoryTheory.Fibered.Inertia.Faithful
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.Closure.Projection
public import ReasLib.CategoryTheory.Fibered.Setoids.Bicategory
public import ReasLib.CategoryTheory.Fibered.Setoids.Hom
import Mathlib.Tactic.CrossRefAttribute

/-!
# Setoid-fibred projection closure

This leaf owns the relative and absolute projection instances showing that
inertia preserves setoid-fibredness.
-/

@[expose] public section

universe u v uS vS uT vT w

namespace CategoryTheory

open BasedCategory BasedFunctor

namespace RelativeInertia

variable {C : Type u} [Category.{v} C]
variable {S : Type uS} [Category.{vS} S]
variable {T : Type uT} [Category.{vT} T]
variable {p : S ⥤ C} {q : T ⥤ C}

namespace Projection

namespace Faithful

/- Proof strategy: equality after applying the relative-inertia projection gives equality of the
underlying arrows by faithfulness of `p`; conclude with `RelativeInertia.hom_ext`. -/

end Faithful

namespace Setoids

/- Proof strategy: use `RelativeInertia.Projection.Groupoids.ofCartesian F` for the
groupoid-valued superclass and `RelativeInertia.Projection.Faithful.ofFaithful F.toFunctor p` for
faithfulness, then apply
`IsFibered.InSetoids.iff_inGroupoids_faithful`. -/

/- Proof strategy: specialize `ofCartesian` to the identity cartesian based
functor. -/

end Setoids

end Projection

end RelativeInertia

namespace BasedCategory

variable {C : Type u} [Category.{v} C]

namespace Inertia

namespace Projection

namespace Setoids

/- Proof strategy: rewrite with `BasedCategory.inertia_p` and use
`RelativeInertia.Projection.Setoids.self`. -/

end Setoids

end Projection

end Inertia

end BasedCategory

end CategoryTheory
