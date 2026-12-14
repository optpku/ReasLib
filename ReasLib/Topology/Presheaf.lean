/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Presheaf.ExtensionByInitial
public import ReasLib.Topology.Sheaves.Stalks.Filtered
public import ReasLib.Topology.Sheaves.Stalks.Pullback
public import ReasLib.Topology.Presheaf.Cech.Basic
public import ReasLib.Topology.Presheaf.Cech.Comparison
public import ReasLib.Topology.Presheaf.Cech.Ordered
public import ReasLib.Topology.Presheaf.Cech.TermIso
public import ReasLib.Topology.Presheaf.Flasque

/-!
# Presheaf-level constructions on topological spaces

This module aggregates presheaf-level API (constructions that do not require the sheaf condition).

- `ExtensionByInitial/`: the jₚ! functor (extension by initial object)
- `Stalks`: filtered stalk functor, stalk comparison for pullback
-/
