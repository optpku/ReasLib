/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Lattice.Distance.Properties
import StacksCheckRecall

/-!
# Additivity of lattice distance

@stack 02MH
-/

@[expose] public section

-- Lemma 10.121.6 (1): lattice distance is additive on three lattices over a
-- one-dimensional Noetherian local domain.  The owner uses the stronger reusable
-- `KrullDim ≤ 1` hypothesis.

-- Lemma 10.121.6 (2): swapping two lattices negates their distance.

