/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Noetherian.CountableDense
import StacksCheckRecall

@[expose] public section

open TopologicalSpace

universe u

/- Lemma 28.5.13: if `S` is a Noetherian scheme and `T ⊆ S` is an infinite dense subset, then
`T` contains a countable subset which is dense in `S`. -/

