/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Size.Fpqc
import StacksCheckRecall

@[expose] public section

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open scoped Cardinal AlgebraicGeometry

/- Lemma 3.9.11: an fpqc covering of `Y` whose arrows factor through
`f : X ⟶ Y` implies `Y.size ≤ X.size`. -/

