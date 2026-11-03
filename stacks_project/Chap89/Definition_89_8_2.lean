/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Blowup.NormalizedSequence
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

universe u

/- Definition 89.8.2: Let `S` be a scheme. Let `Y` be a 2-dimensional Noetherian integral
algebraic space over `S`. We say `Y` has a resolution of singularities by normalized blowups
if there exists a sequence `Y_n ⟶ ⋯ ⟶ Y_1 ⟶ Y_0 ⟶ Y` where each `Y_i` is proper over `Y`,
`Y_0 ⟶ Y` is the normalization, each `Y_i ⟶ Y_{i-1}` is a normalized blowup, and `Y_n` is
regular. -/

