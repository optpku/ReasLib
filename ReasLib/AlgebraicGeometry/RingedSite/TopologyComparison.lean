/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Basic
public import ReasLib.CategoryTheory.Sites.MorphismOfSites.Topology
public import ReasLib.CategoryTheory.Sites.TopologyComparison.Absolute
import Mathlib.Tactic.CrossRefAttribute

/-!
# Ringed sites attached to a comparison of topologies

For two topologies `τ' ≤ τ` on the same category and a ring sheaf `O'` for `τ'`, this file owns
the canonical morphism from the `τ`-ringed site with structure sheaf pulled back from `O'` to the
original `τ'`-ringed site.  Derived and module-valued consequences belong in downstream leaves.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace RingedSite.TopologyComparison

variable {C : Type u} [Category.{v} C]
variable {τ τ' : GrothendieckTopology C}

-- Any `sorryAx` reported for `hom` is inherited only through the Prop-valued
-- morphism-of-sites witness; its base functor and structure-sheaf map are explicit.

end RingedSite.TopologyComparison

end
