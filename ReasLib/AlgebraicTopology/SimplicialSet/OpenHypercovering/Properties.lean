/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialSet.OpenHypercovering.Definition

/-!
# Pointwise properties of open hypercoverings

The predicates in this module record conditions on all opens or all index types of an open
hypercovering.  They are independent of any basis, sheaf, or cohomology application.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u v

namespace SSet
namespace OpenHypercovering

variable {X : Type u} [TopologicalSpace X]

/-- A predicate on opens holds degreewise when it holds for every indexed simplex. -/
@[stacks 01H1 "degreewise predicate on an open hypercovering"]
def degreewise (H : OpenHypercovering.{u, v} X) (P : Opens X → Prop) : Prop :=
  ∀ ⦃Δ : SimplexCategoryᵒᵖ⦄ (i : H.I.obj Δ), P (H.family.openAt i)

/-- An open hypercovering is degreewise nonempty when every indexed open is nonempty. -/
@[stacks 01H5 "degreewise nonempty condition"]
def degreewiseNonempty (H : OpenHypercovering.{u, v} X) : Prop :=
  H.degreewise fun U ↦ (U : Set X).Nonempty

/-- An open hypercovering lies degreewise in `B` when all of its indexed opens belong to `B`. -/
@[stacks 01H6 "degreewise basis-membership condition"]
def degreewiseOpensIn (H : OpenHypercovering.{u, v} X) (B : Set (Opens X)) : Prop :=
  H.degreewise fun U ↦ U ∈ B

/-- An open hypercovering is degreewise finite when each standard simplicial degree has a finite
index type. -/
@[stacks 01H7 "degreewise finite index condition"]
def degreewiseFinite (H : OpenHypercovering.{u, v} X) : Prop :=
  ∀ n : ℕ, Finite (H.I.obj (op <| SimplexCategory.mk n))

end OpenHypercovering
end SSet
