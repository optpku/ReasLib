/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.LocalizedChern.ClosedCover.Newton

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

/- Lemma 42.47.7 (1): The first localized Newton class of a perfect complex vanishing on the intersection
of a two-member closed cover equals its first localized Chern class. -/

/- Lemma 42.47.7 (2): The second localized Newton class of a perfect complex vanishing on the intersection
of a two-member closed cover is `c₁² - 2c₂`, with relative multiplication. -/

/- Lemma 42.47.7 (3): The third localized Newton class of a perfect complex vanishing on the intersection
of a two-member closed cover is `c₁³ - 3c₁c₂ + 3c₃`, with relative multiplication. -/

/- Lemma 42.47.7 (4): The fourth localized Newton class of a perfect complex vanishing on the intersection
of a two-member closed cover is `c₁⁴ - 4c₁²c₂ + 4c₁c₃ + 2c₂² - 4c₄`,
with relative multiplication. -/

/- Lemma 42.47.7 (5): The localized Newton classes of a perfect complex vanishing on the intersection
of a two-member closed cover satisfy the integral Newton recurrence in its localized
Chern classes, with relative multiplication. -/

end AlgebraicGeometry.LocalizedChern
