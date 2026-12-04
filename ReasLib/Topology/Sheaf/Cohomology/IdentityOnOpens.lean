/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaves.Pullback.IdentityOnOpens
public import ReasLib.Topology.Sheaf.Cohomology.Pushforward
import Mathlib.Tactic.CrossRefAttribute

/-!
# Sheaf functors for maps that fix every open

This module reexports the canonical identifications of direct and inverse image
with the identity functor on abelian sheaves when a continuous self-map fixes
every open under preimage. It also reexports the cohomology comparison maps
associated with direct and inverse image along continuous maps.
-/

@[expose] public section

open CategoryTheory TopologicalSpace TopCat

noncomputable section

universe u

namespace CategoryTheory.Sheaf

end CategoryTheory.Sheaf
