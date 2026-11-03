/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Topology.FiniteType.Reduction.Noetherian
import StacksCheckRecall

/-!
# Finite type on reductions implies topological finite type for Noetherian adic rings
-/

@[expose] public section

universe u

open TopologicalRing

/- Lemma 88.12.5: Let `φ : A →+* B` be an arrow of `WAdm^Noeth` satisfying
the condition of Lemma 88.12.1. Then `φ` is topologically of finite type. -/

