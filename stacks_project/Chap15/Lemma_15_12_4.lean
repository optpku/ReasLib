/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Henselian.Pair.Completion
import StacksCheckRecall

/-!
# Henselization and adic completion of a Noetherian pair

This file recalls the clauses of Lemma 15.12.4 from the reusable pair-Henselization completion
API.

@stack 0AGV
-/

@[expose] public section

-- Lemma 15.12.4 (1): `A^∧ → (A^h)^∧` is an isomorphism.

-- Lemma 15.12.4 (2): `A^h` is Noetherian.

-- Lemma 15.12.4 (3): `A → A^h` is flat.

-- Lemma 15.12.4 (4): `A^h → A^∧` is flat.

-- Lemma 15.12.4 (5): `A^h → A^∧` is faithfully flat.

-- The shared owner exposes the concrete comparison maps used by all five clauses.

#check @RingPairCat.adicCompletionMapToHenselization
