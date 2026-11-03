/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.ProjectiveLineFiber
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 43.17.1 (1): if an integral `(n + 1)`-dimensional closed subvariety `W`
of `X × ℙ¹` meets `X × {a}` properly, then the degree-`n` cycle of the
scheme-theoretic fiber equals the intersection cycle `W · (X × {a})`. -/

/- The second clause identifies the fiber cycle on `X` with the pushforward of the
intersection cycle along the first projection. -/

/- The third clause says that the projected difference at two distinct closed fibers is
rationally trivial. -/

/- The fourth clause realizes every rationally trivial cycle as a projected difference at
the fixed distinct closed fibers. -/

