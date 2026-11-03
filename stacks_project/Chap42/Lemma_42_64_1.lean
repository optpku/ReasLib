/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.Dedekind.Intersection
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

/- Lemma 42.64.1: over a locally Dedekind base with dimension function equal to `0`
at closed points and `1` elsewhere, if `X` is smooth over `S` and `Y`, `Z`, `W` are
locally of finite type over `X`, the intersection product on total Chow homology is
associative after pushforward along the canonical fiber-product associator
`(Y ×_X Z) ×_X W ≅ Y ×_X (Z ×_X W)`. -/

