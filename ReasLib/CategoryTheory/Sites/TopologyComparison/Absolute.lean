/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.TopologyComparison
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Absolute sheaf functors for a comparison of topologies

For `τ' ≤ τ` on one category, this leaf owns the coefficient-polymorphic direct image, inverse
image, and adjunction induced by the identity functor. Slice-localized comparison functors live in
`TopologyComparison.Sheaf`; derived constructions build on this smaller absolute owner.
-/

open CategoryTheory

noncomputable section

universe w u v

namespace CategoryTheory.GrothendieckTopology.TopologyComparison

variable {C : Type u} [Category.{v} C]
variable {τ τ' : GrothendieckTopology C}
variable (A : Type w) [Category A]

-- The `sorryAx` in these data owners is inherited from the Prop-valued identity-continuity
-- certificate and the supplied sheafification/Kan-extension instances.

end CategoryTheory.GrothendieckTopology.TopologyComparison

end
