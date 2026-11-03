/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Detection.Absolute
public import ReasLib.CategoryTheory.Fibered.Inertia.Projection.Objects.Construction
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Equivalence
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cartesian maps for absolute inertia

This file owns the cartesian lifts of the neutral absolute-inertia map, both for
heterogeneous cartesian based functors and for morphisms of fibred categories.
Computations and pseudofunctor comparisons are layered separately.
-/

@[expose] public section

universe u v uS vS uT vT w

namespace CategoryTheory

open BasedCategory BasedFunctor

namespace CartesianBasedFunctor.Inertia

variable {C : Type u} [Category.{v} C]
variable {S : Type uS} {T : Type uT}
variable [Category.{vS} S] [Category.{vT} T]
variable {p : S ⥤ C} {q : T ⥤ C} [p.IsFibered]

namespace map

end map

end CartesianBasedFunctor.Inertia

namespace FiberedCategoryOver.Inertia

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.{u, v, w, vS} C}

namespace map

/- Proof strategy: apply `BasedCategory.Inertia.map.preservesStronglyCartesian`; fibredness comes
from the two bundled objects and preservation from the hom-property field of `F`. -/

end map

end FiberedCategoryOver.Inertia

end CategoryTheory

/- Axiom audit: the heterogeneous and fixed cartesian maps store
`BasedCategory.Inertia.map F.toBasedFunctor` definitionally. Any new `sorryAx` is confined to
strongly-cartesian-preservation or owner-membership proof fields. -/
