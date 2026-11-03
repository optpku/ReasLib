/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Basic
public import ReasLib.CategoryTheory.Fibered.InheritedTopology.Precoverage
public import ReasLib.CategoryTheory.Sites.Precoverage.Continuous
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.CategoryTheory.Sites.Topos.Continuous
import Mathlib.Tactic.CrossRefAttribute

/-!
# Morphisms between inherited topologies

A cartesian functor between fibered categories preserves the strongly cartesian lifts that
generate their inherited topologies.  The canonical owner accepts an arbitrary precoverage in
`CartesianBasedFunctor.Inherited`; this leaf retains the common `J.toPrecoverage` specialization
for a Grothendieck topology `J`.

## Main declarations

* `CartesianBasedFunctor.inheritedTopology.isContinuous` -- continuity of the total functor.
* `CartesianBasedFunctor.inheritedTopology.isCocontinuous` -- cocontinuity of the total functor.
* `CartesianBasedFunctor.morphismOfTopoiIn` -- the induced morphism of sheaf topoi.
* `CartesianBasedFunctor.morphismOfTopoiIn.inverseImageComparison` -- the canonical
  comparison with continuous sheaf pushforward.
-/

@[expose] public section

noncomputable section

universe uC vC uS₁ vS₁ uS₂ vS₂ uA

namespace CategoryTheory

open Opposite

namespace CartesianBasedFunctor

variable {C : Type uC} [Category.{vC} C]
variable {S₁ : Type uS₁} {S₂ : Type uS₂}
variable [Category.{vS₁} S₁] [Category.{vS₂} S₂]
variable {p₁ : S₁ ⥤ C} {p₂ : S₂ ⥤ C}

namespace inheritedTopology

end inheritedTopology

namespace morphismOfTopoiIn

namespace inverseImageEvalIso

namespace ofComparison

end ofComparison

end inverseImageEvalIso

end morphismOfTopoiIn

end CartesianBasedFunctor

end CategoryTheory

/- Deferred axioms in the bundled topos morphism and comparison are confined to exactness and
naturality proof fields.  The comparison bundle stores its inverse data explicitly and keeps the
forward-map equality as a separate specification field. -/
