/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.FiniteTypePoints
import StacksCheckRecall

/-!
# Definition 101.18.2

The finite type point predicate and its set-level API for algebraic stacks are
owned by `ReasLib.AlgebraicGeometry.AlgebraicStack.FiniteTypePoints`.

@stack 06FY
-/

@[expose] public section

universe u

/- Definition 101.18.2
Let X be an algebraic stack. A point x ∈ Points X is a finite type point when
the equivalent conditions of Lemma 101.18.1 hold (a locally finite type point
would be more accurate). The set of such points is X_ft-pts, recovered as
finiteTypePoints X.
-/

