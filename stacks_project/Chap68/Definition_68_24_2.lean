/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Unibranch
import StacksCheckRecall

@[expose] public section

universe u

/- Definition 68.24.2 (1): Let `S` be a scheme. Let `X` be a decent algebraic space over `S`.
Let `x ∈ |X|`. We say that `X` is unibranch at `x` if the equivalent conditions of
Lemma 68.24.1 hold. -/

/- Definition 68.24.2 (2): Let `S` be a scheme. Let `X` be a decent algebraic space over `S`.
We say that `X` is unibranch if `X` is unibranch at every `x ∈ |X|`. -/

