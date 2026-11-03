/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Differentials.OpenSubset
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

/- Lemma 29.32.3: for compatible opens `U ⊆ X` and `V ⊆ S`, restriction of
`Ω_{X/S}` to `U` is canonically isomorphic to `Ω_{U/V}`. -/

