/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaf.Subset.General
public import ReasLib.Topology.Sheaf.Subset.Closed

/-!
# Sheaves on subsets

This module re-exports the sheaf modules for arbitrary and closed subspace inclusions.
For an arbitrary subset, the hull of a subspace open is the largest ambient open with
that trace. For a closed subset, the theory describes the essential image of pushforward
in terms of terminal stalks outside the subset, which are zero stalks for sheaves of
abelian groups.
-/
