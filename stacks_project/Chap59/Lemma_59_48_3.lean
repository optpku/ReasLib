/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.ClosedImmersion
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry

universe u

/- Lemma 59.48.3 (1): If `f : X ⟶ Y` is a closed immersion and `p : U ⟶ X` is
syntomic, then syntomic morphisms `V i ⟶ Y` have pullbacks over `X` mapping to
`U` as a Zariski covering. -/

/- Lemma 59.48.3 (2): If `f : X ⟶ Y` is a closed immersion and `p : U ⟶ X` is
smooth, then smooth morphisms `V i ⟶ Y` have pullbacks over `X` mapping to
`U` as a Zariski covering. -/

/- Lemma 59.48.3 (3): If `f : X ⟶ Y` is a closed immersion and `p : U ⟶ X` is
étale, then étale morphisms `V i ⟶ Y` have pullbacks over `X` mapping to
`U` as a Zariski covering. -/

