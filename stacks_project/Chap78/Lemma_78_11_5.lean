/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import stacks_project.Chap79.«79_3_0_2_Pullback»
import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Pullback
import stacks_project.Chap78.Definition_78_11_1_Groupoid
import StacksCheckRecall

open CategoryTheory Limits

universe u

/- Lemma 78.11.5 (1): The target comparison commutes with the first projections;
Stacks `pr₀` is `pullback.fst` and the left vertical map is `targetComparison`. -/

/- Lemma 78.11.5 (2): Composition after the target comparison is the second projection;
Stacks `pr₁` is `pullback.snd`. -/

/- Lemma 78.11.5 (3): The two top rows are isomorphic via the displayed vertical maps;
the left vertical map is `(pr₀, c ∘ (i, 1))`. -/

/- Lemma 78.11.5 (4): The upper lower-left square, with composition and the second
projection, is cartesian. -/

/- Lemma 78.11.5 (5): The lower lower-left square, formed by the two pullback
projections, is cartesian. -/

