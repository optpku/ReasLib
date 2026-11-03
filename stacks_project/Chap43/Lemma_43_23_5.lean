/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.VectorSpace.Line.Avoidance
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 43.23.5: the closed points in a nonempty open subset of `ℙ(V)` are swept out by
projective lines through `p` that avoid `B`. -/

/- There is a projective line through `p` that avoids `B`. -/

