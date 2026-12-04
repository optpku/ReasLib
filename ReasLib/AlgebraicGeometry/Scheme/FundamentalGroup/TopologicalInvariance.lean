/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FundamentalGroup.Fiber
public import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Étale fibre functors and total disconnectedness

This module re-exports the finite étale fibre functor and its automorphism
group, which gives the étale fundamental group at a geometric point. It also
exports Mathlib's API for totally disconnected spaces.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u

