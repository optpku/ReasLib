/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.Dedekind.ExteriorProduct
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

/- Lemma 42.63.5: over a locally Dedekind base with dimension function equal to `0`
at closed points and `1` elsewhere, the exterior product on total Chow homology is
associative after pushforward along the canonical associator
`(X ⨯ Y) ⨯ Z ≅ X ⨯ (Y ⨯ Z)`. -/

