/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.IntervalSplit.GradedPiece
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

/- Exercise 111.30.1: in an abelian category `C`, an object `I` with a finite
decreasing filtration `F` and injective graded pieces `cokernel (F.succInclusion p)`
is isomorphic to their biproduct over some finite interval `Set.Icc a b`.
For every `p`, the stage `F.stage p` corresponds to the tail indexed by `n ≥ p`,
with its inclusion commuting with the ambient isomorphism and the canonical
tail inclusion `biproduct.fromSubtype`. -/

