/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Comparison
import StacksCheckRecall

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSpace
open GroupoidAlgebraicSpace

/- Remark 78.20.4: later chapters write an algebraic space `X` for the stack in sets
`𝒮_X := stackInSets X`. Under that identification the `2`-commutative square of
Lemma 78.20.3 is the familiar square with legs
`s := stackInSets.map G.s.left`, `t := stackInSets.map G.t.left` from
`stackInSets G.R.left` to `stackInSets G.U.left`, and atlas
`π := fppfAtlas G : stackInSets G.U.left ⟶ fppfQuotientStack G`, together with the canonical
`2`-cell `sourceTarget : atlasSource G ⟶ atlasTarget G`. Sections 78.22 and 78.23 later
show that this square is a `2`-fibre product and close to a `2`-coequalizer of `s` and `t`. -/

