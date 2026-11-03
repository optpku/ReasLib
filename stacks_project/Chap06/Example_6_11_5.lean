/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaves.Types.FilterGerm
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite TopologicalSpace Filter TopCat
open CategoryTheory.Limits
open scoped Topology

universe u

noncomputable section

/- The sheaf itself is the canonical `TopCat.sheafToTypes`.  Its generic stalkwise evaluation
API is owned by `Topology.Sheaves.Types.Stalks`; this item only recalls the source-facing map. -/

section

variable {X : TopCat.{u}} (A : X → Type u) (x : X)

/- Example 6.11.5 (1): for the sheaf `U ↦ ∏ y : U, A y`, evaluation at `x` induces a canonical
map from its stalk at `x` to the fiber `A x`. -/

end

section

variable {X : TopCat.{u}} {x : X}
variable (f : ℕ → X) (h_tendsto : Tendsto f atTop (nhds x))

/- The shared owner is formulated for an arbitrary filter, map, and dependent function family.
This example specializes it to the `atTop` filter on `ℕ` and the constant binary family. -/

/- Example 6.11.5 (2): if `f n → x` and the points `f n` are pairwise distinct, then the
binary-function stalk maps onto the tails of binary sequences. -/

/- Example 6.11.5 (3): the set of tails of binary sequences is infinite. -/

/- Example 6.11.5 (4): the evaluation map on the binary-function stalk is not injective under the
convergent, pairwise-distinct sequence hypotheses. -/

end

section

variable {X : TopCat.{u}} (A : X → Type u) (x : X)

/- Example 6.11.5 (5): if every open neighborhood of `x` contains a point whose fiber is empty,
then the stalk at `x` of the dependent-function sheaf is empty. -/

end
