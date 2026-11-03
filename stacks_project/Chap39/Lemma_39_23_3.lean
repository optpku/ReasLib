/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.FiniteLocallyFree
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/-
Lemma 39.23.3: A groupoid scheme with finite locally free source and target maps decomposes
into invariant clopen opens on which both maps have the same positive rank.
-/

