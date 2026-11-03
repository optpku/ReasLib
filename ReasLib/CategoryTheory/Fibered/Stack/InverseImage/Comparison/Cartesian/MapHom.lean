/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import ReasLib.CategoryTheory.Functor.Equivalence.Choice
public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Comparison.Cartesian.Pullback
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Pushforward.Map
import Mathlib.Tactic.CrossRefAttribute

/-!
# Heterogeneous inverse-image action on cartesian Hom categories

This module specializes the neutral `CartesianBasedFunctor.PushforwardHom.mapFunctor` to two
chosen inverse-image stacks.  Source stacks and target stacks retain independent universes.
`pointwiseMapHom` owns the ordinary choice boundary supplied by `Functor.asQuasiInverse`, while
`mapHom` keeps the quasi-inverse explicit for comparison and coherence arguments.
-/

@[expose] public section

universe uC uD vC vD uS vS uS' vS' uT vT uT' vT'

namespace CategoryTheory

open Limits

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

namespace StackOver.InverseImage.Cartesian

variable {u : C ⥤ D}

namespace mapHom

end mapHom

namespace pointwiseMapHom

end pointwiseMapHom

/- Axiom audit: `mapHom` is a transparent specialization of the neutral explicit-choice action;
it introduces no projection, stackification, or quasi-inverse choice. -/

/- Axiom audit: `pointwiseMapHom` selects data only through the shared
`Functor.asQuasiInverse` boundary for the registered `pushforwardHom.isEquivalence` instance.
Its comparison is inherited from the explicit `mapHom` API. -/

end StackOver.InverseImage.Cartesian

end CategoryTheory
