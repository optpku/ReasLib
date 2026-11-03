/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.CohomologicalDescent
public import ReasLib.AlgebraicTopology.SimplicialSet.OpenHypercovering.TopCat

/-!
# Cohomological descent for open hypercoverings

An open hypercovering supplies a simplicial family of opens, hence a canonical augmented
simplicial topological space.  All degreewise pullback, page-one, descent, and convergence
interfaces are inherited from the category-level `SimplicialObject.Augmented` owner.  The source
remark points forward to the cohomological-descent theorem; it does not provide an existence
construction, so this leaf is a source-facing recall rather than an unconditional existence API.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u v

namespace SSet.OpenHypercovering

variable {X : TopCat.{max u v}} (H : OpenHypercovering.{max u v, v} X)

end SSet.OpenHypercovering

namespace SSet.OpenHypercovering.ulift

variable {X : Type u} [TopologicalSpace X]
variable (H : OpenHypercovering.{u, v} X)

end SSet.OpenHypercovering.ulift
