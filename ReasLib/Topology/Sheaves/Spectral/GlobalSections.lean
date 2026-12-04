/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Spectral.Basic
public import Mathlib.Topology.Sheaves.Functors
public import ReasLib.Topology.Category.TopCat.Subset

/-!
# Global sections on spectral spaces

This module re-exports the basic theory of spectral spaces, functors on sheaves, and
the canonical inclusion of a subset with the subspace topology into its ambient space.
-/

@[expose] public section

open CategoryTheory Opposite TopCat TopologicalSpace

noncomputable section

universe u

namespace TopCat.Sheaf

end TopCat.Sheaf

end
