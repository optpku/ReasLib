/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Pullback
public import stacks_project.Chap78.Definition_78_11_1_Groupoid
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits

universe u

/- Lemma 78.11.4 (1): The square formed by the two projections from the algebraic space of
composable arrows and the source and target maps is a fibre product; Stacks `pr₀` is
`pullback.fst G.s G.t` and `pr₁` is `pullback.snd G.s G.t`. -/

/- Lemma 78.11.4 (2): The square formed by composition, the second projection, and two copies
of the source map is a fibre product. -/

/- Lemma 78.11.4 (3): The square formed by the first projection, composition, and two copies
of the target map is cartesian. -/

