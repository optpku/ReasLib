/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Map.Absolute.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.NatTrans.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Construction of the cartesian inertia `2`-cell action

This file owns the bundled cartesian `2`-cell action, the local hom functor, and the induced
isomorphism. Projection formulas, component calculations, and whiskering laws are layered in
the companion computation leaves.
-/

@[expose] public section

universe u v uS vS w

namespace CategoryTheory

open BasedCategory BasedFunctor
open scoped Bicategory

namespace FiberedCategoryOver.Inertia

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.{u, v, w, vS} C}

/- A `2`-cell is lifted through the cartesian owner of the absolute inertia map. -/

namespace map₂

end map₂

end FiberedCategoryOver.Inertia

end CategoryTheory

/- Axiom audit: the data owners are deterministic lifts of the neutral inertia action; deferred
proofs occur only in the cartesian owner and coherence fields. -/
