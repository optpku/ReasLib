/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Topology.Algebra.Ring.Taut
import StacksCheckRecall

/-!
# Lemma 87.5.5

If a composite of continuous homomorphisms of linearly topologized rings is taut, then
the second homomorphism is taut.
-/

@[expose] public section

universe u v w

/- Lemma 87.5.5: Let `A → B` and `B → C` be continuous homomorphisms of linearly
topologized rings. If `A → C` is taut, then `B → C` is taut. -/

