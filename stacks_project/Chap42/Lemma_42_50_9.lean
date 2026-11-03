/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.LocalizedChern.ClosedCover.Comparison

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

open ChernClass.Derived

/- Lemma 42.50.9 (1): a localized Newton class characterized on a closed cover for the
restriction of `E` to `X₂` agrees with the canonical localized Newton class when the restriction
of `E` to `X₁` vanishes. -/

/- Lemma 42.50.9 (2): a localized Chern class characterized on a closed cover for the
restriction of `E` to `X₂` agrees with the canonical localized Chern class when the restriction
of `E` to `X₁` is a degree-zero finite locally free module of rank below `p`. -/

end AlgebraicGeometry.LocalizedChern
