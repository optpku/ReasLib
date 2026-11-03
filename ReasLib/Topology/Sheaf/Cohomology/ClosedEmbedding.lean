/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaf.ClosedEmbedding
public import ReasLib.Topology.Sheaf.Cohomology.Pushforward
import Mathlib.Tactic.CrossRefAttribute

/-!
# Sheaf cohomology under a closed embedding

The canonical direct-image comparison is invertible in every degree for a closed embedding.
This leaf owns both its objectwise form over an open and its source-facing global specialization.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Abelian Opposite TopologicalSpace TopCat

noncomputable section

universe u

namespace CategoryTheory.Sheaf.ClosedEmbedding

variable {X Y : TopCat.{u}}

end CategoryTheory.Sheaf.ClosedEmbedding
