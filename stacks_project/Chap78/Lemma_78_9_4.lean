/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RepresentableTorsor
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 78.9.4: Let `S` be a scheme. Let `G` be a group algebraic space over `S`.
Let `X` be an algebraic space over `S` with a `G`-action. Then `X` is an fppf
`G`-torsor in the sense of Definition 78.9.3 if and only if `X` is a `G`-torsor
on `(Sch/S)_fppf` in the sense of Definition 21.4.1. -/

