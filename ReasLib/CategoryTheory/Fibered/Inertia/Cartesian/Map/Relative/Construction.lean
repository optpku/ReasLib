/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Detection.Relative
public import ReasLib.CategoryTheory.Fibered.Inertia.Projection.Objects.Construction
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Equivalence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cartesian maps for relative inertia

This file owns the cartesian map induced by an invertible square of fibred-category
morphisms and the cartesian comparison from relative to absolute inertia. Their based,
total, and component computations are layered separately.
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor
open scoped Bicategory

namespace FiberedCategoryOver.RelativeInertia

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.{u, v, w, vS} C}

namespace map

/- Proof strategy: apply
`BasedCategory.RelativeInertia.map.preservesStronglyCartesian` to `F₁.property` and `G.property`;
the remaining square is `FiberedCategoryOver.toBasedFunctorIso comm`. -/

end map

namespace toInertia

/- Proof strategy: apply
`BasedCategory.RelativeInertia.toInertia.preservesStronglyCartesian` to `F.property`. -/

end toInertia

end FiberedCategoryOver.RelativeInertia

end CategoryTheory

/- Axiom audit: both cartesian maps store the corresponding canonical based functor
definitionally. Any new `sorryAx` is confined to strongly-cartesian-preservation or
owner-membership proof fields. -/
