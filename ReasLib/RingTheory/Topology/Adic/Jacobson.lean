/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Noetherian.Basic
public import ReasLib.RingTheory.Topology.Adic.Complete

/-!
# Jacobson special fibers of adic rings

For an adic Noetherian topological ring, Jacobsonness of the quotient by an
ideal of definition is independent of the chosen ideal of definition.
-/

@[expose] public section

universe u

