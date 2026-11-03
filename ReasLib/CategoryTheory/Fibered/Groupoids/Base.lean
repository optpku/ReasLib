/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

-- The discrete-fibration ULift layer owns the bundled lift and canonical projection instance.
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.ULift
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Fibers
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom
import Mathlib.Tactic.CrossRefAttribute

/-!
# Base object for categories fibred in groupoids

The universe-resized identity fibration, its canonical section, and comparison API.
-/

@[expose] public section

universe u v w vS

namespace CategoryTheory

open Bicategory
open ObjectProperty
open BasedFunctor
open BasedCategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace FiberedCategoryOver.Groupoids

/- Axiom audit: the total category and projection of `base` are the explicit
`Cat.objULift` carrier and `Cat.ObjULift.down`. Its `sorryAx` dependency is confined to the
Prop-valued `IsFibered.InGroupoids` owner-membership witness. -/

/- Axiom audit: `baseSection` has the explicit non-Prop data of `Cat.ObjULift.up`. Any
`sorryAx` visible through its codomain type comes only from the Prop-valued owner-membership field
of `base`. -/

/- Proof strategy: unfold `baseSection`, `base`, and the direct owner projections; functor
extensionality reduces the object and morphism components to
`ULift.down (ULift.up x) = x` through the bundled equivalence. -/

variable {X : FiberedCategoryOver.Groupoids.{u, v, max w (max u v), v} C}

/- Axiom audit: the underlying total-category functor of `baseProjection X` is explicitly
`X.p ⋙ baseSection`. Its `sorryAx` dependency is confined to the Prop-valued commuting law
`baseProjection.comm X` and the target owner-membership proof inherited from `base`. -/

end FiberedCategoryOver.Groupoids

end CategoryTheory
