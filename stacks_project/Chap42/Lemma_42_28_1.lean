/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.FirstChern.Commutativity
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

/- Lemma 42.28.1: for two invertible modules on an integral scheme, intersecting the
relative divisor cycle of either chosen nonzero meromorphic section with the first Chern
class of the other module gives the same class. Taking `k = n - 2` recovers the source
indexing in `CH_{n - 2}(X)`. -/

