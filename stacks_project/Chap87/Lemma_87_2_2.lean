/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalScheme.Sheaf
import StacksCheckRecall

/-!
# Lemma 87.2.2

The functor of points of a formal scheme is a sheaf for the fpqc topology.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

/- Lemma 87.2.2. The functor of points of a formal scheme satisfies the sheaf
condition for fpqc coverings on a small bound-closed category of test schemes. -/

