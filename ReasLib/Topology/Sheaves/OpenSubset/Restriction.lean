/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaves.OpenSubset
public import ReasLib.Topology.Sheaves.Pullback.Composition

/-!
# Sheaf restriction along open-subspace inclusions

This module owns composition comparisons for the `Topology.IsOpenEmbedding.sheafPullback` model
of restriction along the canonical inclusions of open subspaces.  Unlike
`TopCat.Sheaf.pullback`, this model is available for an arbitrary coefficient category, so it is
the appropriate common layer for open-cover descent data.
-/

@[expose] public section

open CategoryTheory TopCat TopologicalSpace
open TopologicalSpace.Opens

noncomputable section

universe w v

namespace TopCat.Opens.Subspace

variable {X : TopCat.{w}}

end TopCat.Opens.Subspace
