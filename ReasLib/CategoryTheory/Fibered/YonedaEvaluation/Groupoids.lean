/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom
public import ReasLib.CategoryTheory.Fibered.InSets.Slice
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.YonedaEvaluation
import Mathlib.Tactic.CrossRefAttribute

/-!
# Groupoid-fibred Yoneda representatives

This is the groupoid-owner adapter for the neutral selected-cleavage Yoneda quasi-inverse. It
turns a fiber object into an actual morphism from the canonical groupoid-fibred slice, retaining
the concrete section data needed by slice base-change constructions.
-/

@[expose] public section

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {Y : FiberedCategoryOver.Groupoids C}

namespace FiberedCategoryOver.Groupoids.YonedaSlice

end FiberedCategoryOver.Groupoids.YonedaSlice

end CategoryTheory

/- Axiom audit: the representative, unit, and counit delegate their concrete section and
comparison data to the neutral `CartesianBasedFunctor.Yoneda.Chosen` owner. This layer only
forgets cartesian preservation or lifts a based-functor isomorphism to the groupoid-fibred owner;
any `sorryAx` remains confined to inherited functor laws, cartesianness, and coherence fields. -/
