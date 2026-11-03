/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.DescentData.Sheaf
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u v

/- Lemma 74.23.1 (1): for a scheme `S` and an fppf covering `{Xᵢ → X}` of algebraic spaces
over `S`, descent data `(Vᵢ, φᵢⱼ)` relative to the covering are equivalent to sheaves
`F` on `(Sch/S)_fppf` endowed with a map `F ⟶ X` such that each `Xᵢ ×_X F` is an
algebraic space. -/

/- Lemma 74.23.1 (2): under the equivalence, `Xᵢ ×_X F` corresponds to `Vᵢ`. -/

/- Lemma 74.23.1 (3): `F` is an algebraic space if and only if the corresponding
descent datum is effective. -/

