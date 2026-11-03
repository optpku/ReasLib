/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Pushforward.Map.Fibered
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Pushforward.Map
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pushforward and stackification

An explicitly certified localized pushforward map preserves a stackification after
postcomposition with any stackification of its target. The universe-polymorphic owner is stated
for cartesian based functors; the fixed-owner statement is its `FiberedCategoryOver`
specialization. Neither a chosen inverse image nor a morphism-of-sites package is part of the
mathematical statement.

The same import exposes the universe-polymorphic pushforward Hom functor, its pullback
comparison, and transport through an explicitly supplied quasi-inverse. These constructions
remain in the `CartesianBasedFunctor.PushforwardHom` namespace, so downstream developments can
use them without passing through a bundled inverse-image stack.

## Main declarations

* `CartesianBasedFunctor.IsStackification.pushforward_comp` -- compatibility of pushforward
  with heterogeneous stackifications.
* `CartesianBasedFunctor.PushforwardHom.functor` -- the neutral pushforward Hom functor.
* `CartesianBasedFunctor.PushforwardHom.pullbackComparison` -- its canonical pullback
  comparison.
* `CartesianBasedFunctor.PushforwardHom.mapFunctor` -- transport through an explicit
  quasi-inverse, with comparison and choice-coherence API.
-/

@[expose] public section

universe uC uD uS uT uR vC vD vS vT vR w₀ w₁

namespace CategoryTheory

open Limits

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

namespace CartesianBasedFunctor.IsStackification

variable {S : Type uS} {T : Type uT} {R : Type uR}
variable [Category.{vS} S] [Category.{vT} T] [Category.{vR} R]
variable {p : S ⥤ C} {q : T ⥤ C} {r : R ⥤ D}

end CartesianBasedFunctor.IsStackification

namespace FiberedCategoryOver.Hom.IsStackification

end FiberedCategoryOver.Hom.IsStackification

end CategoryTheory
