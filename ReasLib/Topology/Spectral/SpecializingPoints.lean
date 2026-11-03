/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Spectral.CompactOpenIntersection

/-!
# Spectral spaces of points specializing to a constructible subset

The generic difference cone for a directed compact-open intersection lives in
`ReasLib.Topology.CompactOpen.Difference`. This module owns the specialization
`W = nhdsKer E` and its spectral consequences.
-/

@[expose] public section

universe u

open CategoryTheory Set TopologicalSpace Topology

variable {X : Type u} [TopologicalSpace X]

