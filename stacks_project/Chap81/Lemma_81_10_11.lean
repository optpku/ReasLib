/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FormalGlueing.Fpqc
import StacksCheckRecall

/-!
# Lemma 81.10.11

In Situation 81.10.6, the two-arrow family `{U ⟶ X, Y ⟶ X}` with
`U = closedImmersionComplement i` admits a refining fpqc covering of `X`.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.SemiRepresentableFamily.Over

universe u

/- Lemma 81.10.11: In Situation 81.10.6 there exists an fpqc covering
`{X_i ⟶ X}_{i ∈ I}` refining the family `{U ⟶ X, Y ⟶ X}`, where
`U` is `closedImmersionComplement i`. -/

