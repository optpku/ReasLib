/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Topology.FiniteType.Reduction.Taut
import StacksCheckRecall

/-!
# Taut topologically finite type maps are finite type on reductions
-/

@[expose] public section

universe u

open TopologicalRing

/- Lemma 88.12.4: Let `φ : A →+* B` be an arrow of `WAdm^count`. If `φ` is taut
and topologically of finite type, then `φ` satisfies the finite type on
reduction condition of Lemma 88.12.1. -/

