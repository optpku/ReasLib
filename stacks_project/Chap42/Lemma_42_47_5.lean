/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.LocalizedChern.ClosedCover.ProperPushforward

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry

/- Lemma 42.47.5 (1): for nested set-theoretic closed covers, proper pushforward from
`X₂'` to `X₂` of the localized Newton class of `E₂|X₂'` is the original
localized Newton class of `E₂`. -/

/- Lemma 42.47.5 (2): for nested set-theoretic closed covers, proper pushforward from
`X₂'` to `X₂` of the localized Chern class of `E₂|X₂'` is the original localized Chern
class of `E₂`. The source prints the right-hand side as `c_p(E₂)`, which is ill-typed:
the left-hand side lies in `A^p(X₂ → X)`. As in the parallel Newton clause and the
one-line proof via the characterization in Lemma 0F9H, the intended
right-hand side is the localized class `c'_p(E₂) ∈ A^p(X₂ → X)`. -/

end AlgebraicGeometry
