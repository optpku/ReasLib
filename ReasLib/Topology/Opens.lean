/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Opens.Instances
public import ReasLib.Topology.Opens.Cover
public import ReasLib.Topology.Opens.Basis
public import ReasLib.Topology.Opens.Inclusion
public import ReasLib.Topology.Opens.Point
public import ReasLib.Topology.Opens.QuasiCompact
public import ReasLib.Topology.Opens.Subspace
public import ReasLib.Topology.Opens.SectionComparison

/-!
# Open subsets of a topological space

This module collects the interfaces for indexed open covers, topological bases,
and quasi-compact opens in the site of opens. It also re-exports the comparison
between opens of an open subspace and ambient opens contained in it, together
with the corresponding comparison of sheaf sections.
-/
